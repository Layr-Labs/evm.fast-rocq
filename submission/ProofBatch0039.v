From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0018 ProofBatch0024 ProofBatch0022 ProofBatch0025 ProofBatch0015 ProofBatch0005 ProofBatch0026 ProofBatch0006 ProofBatch0023 ProofBatch0004 ProofBatch0009 ProofBatch0036 ProofBatch0030 ProofBatch0016 ProofBatch0037 ProofBatch0028 ProofBatch0033 ProofBatch0007 ProofBatch0029 ProofBatch0012 ProofBatch0038 ProofBatch0013 ProofBatch0001 ProofBatch0034 ProofBatch0019 ProofBatch0011 ProofBatch0003 ProofBatch0021 ProofBatch0008 ProofBatch0010 ProofBatch0031 ProofBatch0032 ProofBatch0035 ProofBatch0020.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.

Module Qz600.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Definition split_end_store:=panLang.Store(prior_length_address(strlit "count"))(Op Sub[loc "len";loc "prev"]).
Definition split_result:=panLang.Return(panLang.RStruct[loc "arr";loc "count"]).
Lemma split_after_reserve_shape:split_after_reserve=
Dec(strlit "i")One(panLang.Const(n2w 0))(Dec(strlit "prev")One(loc "first")(Seq(While split_loop_test split_row)(Seq split_end_store split_result))).
Proof. reflexivity. Qed.
Lemma split_after_reserve_prefix {F}(s t:state 64 F) ret arr n:mapped s ->
has_word s(strlit "arr")arr ->has_word s(strlit "count")(n2w n) ->8<=w2n arr<=w2n heap_limit ->n<1073741824 ->
evaluate(split_after_reserve,s)=(Some(panSem.Return ret),t) ->below_split_array s t arr.
Proof.
intros M A C Fit N Run;rewrite split_after_reserve_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(i & u & [= <-] & U & ->).
destruct(returned_decl _ _ _ _ _ _ _ U) as(prev & v & P & V & ->).
lazymatch type of V with evaluate(_,?st)=_=>set(en:=st) in V end.
assert(Ae:has_word en(strlit "arr")arr) by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact A]]).
assert(Ce:has_word en(strlit "count")(n2w n)) by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact C]]).
assert(I:has_word en(strlit "i")(n2w 0)) by(apply bind_other;[discriminate|apply bind_same]).
destruct(Qzc7.seq_return_after (While split_loop_test split_row) _ _ _ _ (fun st fin r E=>byte_flow_sound (While split_loop_test split_row) eq_refl st fin (Some(panSem.Return r)) E) V) as(z & Loop & Finish).
pose proof(split_loop_prefix arr n 0 en z M Ae I Ce Fit (N.le_0_l _) N Loop) as Keep.
assert(Az:has_word z(strlit "arr")arr) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "arr") (While split_loop_test split_row) eq_refl _ _ _ Loop Logic.I);exact Ae).
assert(Cz:has_word z(strlit "count")(n2w n)) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "count") (While split_loop_test split_row) eq_refl _ _ _ Loop Logic.I);exact Ce).
destruct(return_after_store _ _ _ _ _ _ Finish) as(last & Put & End).
pose proof(prior_length_store z last _ _ arr n (mapped_preserved _ _ _ _ Loop M) Az Cz Fit N Put) as W.
unfold split_result in End;rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct(eval last _) in End;try discriminate End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End];intros a L;change(memory last a=memory s a);exact(eq_trans(W a L)(Keep a L)).
Qed.
Theorem split_allocation_prefix {F}(s t:state 64 F) ret arr n:mapped s ->heap_ptr_at s arr ->8<=w2n arr<=w2n heap_limit ->
has_word s(strlit "count")(n2w n) ->n<1073741824 ->evaluate(split_array_site,s)=(Some(panSem.Return ret),t) ->
below_split_array s t arr.
Proof.
intros M H Fit Count N Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & u & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st u _ val (proj1 M) eq_refl Call) as(h & Hp & _ & _ & -> & Mem & _) end.
change(heap_ptr_at s h) in Hp;unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st) in Tail end.
assert(Ce:has_word en(strlit "count")(n2w n)) by(apply bind_other;[discriminate|exact Count]).
pose proof(split_after_reserve_prefix en last ret arr n (mapped_preserved _ _ _ _ Call M) (bind_same _ _ _) Ce Fit N Tail) as W.
intros a L;change(memory last a=memory s a);rewrite W by exact L;exact(f_equal(fun mem=>mem a)Mem).
Qed.
End Qz600.

Module Qz601.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz600.
Definition split_first_guard:=match split_ssz_body with Seq g _=>g|_=>panLang.Skip end.
Definition split_nonempty:=match split_ssz_body with Seq _ p=>p|_=>panLang.Skip end.
Lemma split_reserve_path:prefix_target split_array_mark [] split_nonempty=Some split_array_site.
Proof. reflexivity. Qed.
Theorem installed_split_prefix {F}(start s t:state 64 F) ret arr:mapped start ->mapped s ->reached Qz15.entry_call start split_ssz_body s ->
heap_ptr_at s arr ->8<=w2n arr<=w2n heap_limit ->evaluate(split_ssz_body,s)=(Some(panSem.Return ret),t) ->below_split_array s t arr.
Proof.
intros Ms M Site H Fit Run;pose proof(proj1 Ms) as Cs;change(evaluate(Seq split_first_guard split_nonempty,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_first_guard,s)) as[r u] eqn:G in Run.
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) split_first_guard eq_refl s u r (proj1 M) G) as MG.
destruct r as[r|] in G,MG,Run.
{ injection Run as _ <-;intros a _;exact(f_equal(fun obs=>fst obs a)MG). }
assert(Su:reached Qz15.entry_call start split_nonempty u) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ G)]).
destruct(checked_prefix_path _ _ _ _ split_reserve_path _ _ _ _ _ Su Run) as(b & last & P & At & _ & Body).
destruct(before_mark_state _ _ _ _ _ P) as(pre & Cut & Before).
pose proof(mapped_preserved _ _ _ _ G M) as Mu.
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) (before_mark split_array_mark split_nonempty) eq_refl u pre _ (proj1 Mu) Cut) as Clean.
assert(B:memory_globals b=memory_globals s) by(exact(eq_trans(eq_sym Before)(eq_trans Clean MG))).
assert(Hb:heap_ptr_at b arr) by(unfold heap_ptr_at;rewrite(f_equal snd B:globals b=globals s);exact H).
destruct(allocated_split_count start b Cs At) as(cnt & Count & Limit).
rewrite <-(n2w_w2n cnt) in Count.
assert(Mb:mapped b) by exact(path_mapped _ _ _ _ Ms At).
pose proof(split_allocation_prefix b last ret arr (w2n cnt) Mb Hb Fit Count Limit Body) as W.
destruct(caller_path_exit_memory _ _ _ _ _ P _ _ Body) as(z & R & Out);rewrite Run in R;injection R as <-.
intros a L;rewrite(f_equal fst Out:memory t=memory last),W by exact L;exact(f_equal(fun obs=>fst obs a)B).
Qed.
End Qz601.

Module Qz602.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.


Definition decoder_raw_mark(p:prog 64):=match p with Seq(panLang.Store(Op Add[Var Local k;panLang.Const off])(Var Local src)) _=>
bool_decide(k=strlit "pl") &&(w2n off=?0)&&bool_decide(src=strlit "p")|_=>false end.
Definition after_raw_install:=marked_tail decoder_raw_mark decoder.
End Qz602.

Module Qz603.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.
Lemma nonzero_division_data {F}(s t:state 64 F) r b:code s=guest_table ->has_word s(strlit "b")b ->b<>n2w 0 ->
evaluate(function_body guestFn_udivmod,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros C B NZ E;rewrite division_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(zero_divisor_guard,s)=(None,s)).
{ rewrite evaluate_eqn;cbn [zero_divisor_guard function_body guestFn_udivmod body evaluate_body eval];rewrite B.
cbn [word_cmp ValWord];rewrite(bool_decide_eq_false_2 (b=n2w 0) NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(read_only_sound no_reads no_reads_sound (Seq short_dividend_guard initialize_division) eq_refl s t r C E).
Qed.
Lemma ssz_offsets_data {F}:@preserves_data F (function_body guestFn_ssz_check_offsets).
Proof. apply(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) _);vm_compute;reflexivity. Qed.
Definition fixed_count_tail:=match function_body guestFn_ssz_fixed_list_count with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem fixed_count_data {F}(s t:state 64 F) ret size:code s=guest_table ->has_word s(strlit "sz")size ->size<>n2w 0 ->
evaluate(function_body guestFn_ssz_fixed_list_count,s)=(Some(panSem.Return ret),t) ->memory_globals t=memory_globals s.
Proof.
intros C Size Nonzero E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Body & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Size in Args;destruct(FLOOKUP(locals s)(strlit "len")) as[v|] eqn:L in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Body with evaluate(_,?entry)=_=>pose proof(nonzero_division_data entry z _ size C eq_refl Nonzero Body) as D end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) fixed_count_tail eq_refl st last _ (eq_trans(evaluate_code_invariant _ _ _ _ Body) C) Tail) as Rem end.
exact(eq_trans Rem D).
Qed.
End Qz603.

Module Qz604.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz601 Qz602 Qz603 Qz1ba Qzd6.
Definition width_slots {F}(s:state 64 F)(keys:list mlstring):=forall k,List.In k keys ->forall v,FLOOKUP(locals s)k=Some v ->exists w,v=ValWord w.
Definition protects_payload keys(p:prog 64):=forall F(s t:state 64 F) pl scratch,
mapped s ->has_word s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n pl ->w2n pl+136<dimword 64 ->width_slots s keys ->
evaluate(p,s)=(None,t) ->globals t=globals s /\memory t pl=memory s pl.
Lemma payload_protects_upper keys off e:0<off<136 ->protects_payload keys(panLang.Store(increment(strlit "pl")(n2w off))e).
Proof.
intros O F s t pl scratch M Pl Sc Below Fit Words Put;split;[exact(proj2(store_keeps_bindings _ _ _ _ Put))|].
eapply(store_above s t (increment(strlit "pl")(n2w off)) e _ (w2n pl+1) M (increment_eval _ _ _ _ Pl));[rewrite frame_slot_offset by lia;lia|exact Put|lia].
Qed.
Definition offset_destination(off:N):exp 64:=if off=?0 then Var Global(strlit "ssz_offs") else Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w off)].
Lemma payload_scratch_store keys off k:off<32 ->List.In k keys ->protects_payload keys(panLang.Store(offset_destination off)(Var Local k)).
Proof.
intros Off InK F s t pl scratch M Pl Sc Below Fit Words Put;split;[exact(proj2(store_keeps_bindings _ _ _ _ Put))|].
destruct(stored_value _ _ _ _ Put) as(v & V);destruct(Words k InK v V) as(w & ->).
assert(D:eval s(offset_destination off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold offset_destination;destruct(N.eqb_spec off 0) as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn [eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
apply(store_scalar_other _ _ _ _ _ _ D V Put);intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
Lemma payload_readonly keys p:arithmetic_read_only (arithmetic_reader 5) p=true ->protects_payload keys p.
Proof. intros H F s t pl scratch M _ _ _ _ _ E;pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) p H s t None(proj1 M)E) as Eq;split;[exact(f_equal snd Eq)|exact(f_equal(fun obs=>fst obs pl)Eq)]. Qed.
Lemma payload_prefix_seq keys x y:(forall k,Qz8e.framed k x=true) ->protects_payload keys x ->protects_payload keys y ->protects_payload keys(Seq x y).
Proof.
intros Frame X Y F s t pl scratch M P Sc Before Fit W E;destruct(seq_done _ _ _ _ E) as(u & H & T).
destruct(X F s u pl scratch M P Sc Before Fit W H) as(G & Mem).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k) by(intro k;exact(Qz8e.framed_sound k x(Frame k)_ _ _ H Logic.I)).
assert(Pu:has_word u(strlit "pl")pl) by(unfold has_word;rewrite L;exact P).
assert(Wu:width_slots u keys) by(intros k K v;rewrite L;apply W,K).
destruct(Y F u t pl scratch (mapped_preserved _ _ _ _ H M) Pu ltac:(rewrite G;exact Sc) Before Fit Wu T) as(Gt & M2);split;congruence.
Qed.
Lemma payload_prefix_declare keys k sh op args body:k<>strlit "pl" ->protects_payload(k::keys)body ->
protects_payload keys(Dec k sh (Op op args)body).
Proof.
intros Diff Inner F s t pl scratch M P Sc Below Fit W E;destruct(normal_decl _ _ _ _ _ _ E) as(v & u & Ev & Body & ->).
destruct(op_returns_word s op args v Ev) as(w & ->).
assert(Wb:width_slots (set_var k(ValWord w)s)(k::keys)).
{ intros nm [<-|InK] v V;cbn [locals set_var set_locals] in V;rewrite FLOOKUP_UPDATE in V.
- destruct(decide(k=k)) in V;[injection V as <-;exists w;reflexivity|congruence].
- destruct(decide(k=nm)) as[->|Ne];[injection V as <-;eauto|exact(W nm InK v V)]. }
exact(Inner F (set_var k (ValWord w)s) u pl scratch M (bind_other _ _ _ _ _ Diff P) Sc Below Fit Wb Body).
Qed.
Definition payload_split_mark:=binding_name "txs".
Definition raw_to_split:=before_mark payload_split_mark after_raw_install.
Theorem payload_kept_to_split:protects_payload [] raw_to_split.
Proof.
repeat first[apply payload_prefix_seq;[intro;reflexivity| |]|apply payload_prefix_declare;[discriminate|]|
apply payload_protects_upper;lia|
apply(payload_scratch_store _ 0);[lia|cbn;auto]|apply(payload_scratch_store _ 8);[lia|cbn;auto]|
apply(payload_scratch_store _ 16);[lia|cbn;auto]|apply(payload_scratch_store _ 24);[lia|cbn;auto]|
apply payload_readonly;vm_compute;reflexivity].
Qed.
End Qz604.

Module Qz605.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz601 Qz602 Qz603 Qz1ba Qzd6.
Definition positive_payload_stores(p:prog 64):=forall F(s t:state 64 F)pl ret,mapped s ->has_word s(strlit "pl")pl ->
w2n pl+136<dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t pl=memory s pl.
Lemma payload_return_base:positive_payload_stores(panLang.Return(loc "pl")).
Proof. intros F s t pl ret M P Fit E;pose proof(returned_expression _ _ _ _ E) as V;change(FLOOKUP(locals s)(strlit "pl")=Some ret) in V;rewrite P in V;injection V as <-;apply return_local_state in E;subst;auto. Qed.
Lemma payload_upper_step {F} off e(s t:state 64 F)pl:mapped s ->has_word s(strlit "pl")pl ->0<off<136 ->w2n pl+136<dimword 64 ->
evaluate(panLang.Store(increment(strlit "pl")(n2w off))e,s)=(None,t) ->has_word t(strlit "pl")pl /\memory t pl=memory s pl.
Proof.
intros M P O Fit Put;split;[unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact P|].
apply(store_above s t (increment(strlit "pl")(n2w off)) e _ (w2n pl+1) M (increment_eval _ _ _ _ P));[rewrite frame_slot_offset by lia;lia|exact Put|lia].
Qed.
Lemma payload_upper_cons off e p:0<off<136 ->positive_payload_stores p ->
positive_payload_stores(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)p).
Proof.
intros Off Tail F s t pl ret M P Fit E;destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & End).
destruct(payload_upper_step off e s u pl M P Off Fit Put) as(Pu & W).
destruct(Tail F u t pl ret (mapped_preserved _ _ _ _ Put M) Pu Fit End);split;congruence.
Qed.
Definition after_fixed_count:=match find_binding(strlit "nwd")(function_body guestFn_decode_payload) with Some(DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Example installed_payload_upper:positive_payload_stores after_fixed_count.
Proof. repeat first[apply payload_upper_cons;[lia|]|apply payload_return_base]. Qed.
Definition payload_after_split:=match find_binding(strlit "txs")(function_body guestFn_decode_payload) with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Lemma payload_after_split_safe:positive_payload_stores payload_after_split.
Proof.
intros F s t pl ret M P Fit E;destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Rest);destruct(return_after_store _ _ _ _ _ _ Rest) as(v & Put2 & Bind).
destruct(payload_upper_step 32 _ s u pl M P ltac:(lia) Fit Put) as(Pu & Wu);pose proof(mapped_preserved _ _ _ _ Put M) as Mu.
destruct(payload_upper_step 40 _ u v pl Mu Pu ltac:(lia) Fit Put2) as(Pv & Wv);pose proof(mapped_preserved _ _ _ _ Put2 Mu) as Mv.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as(vs & pc & ls & rt & val & z & last & Args & Look & Body & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP] in Args;let e:=match type of Args with context[eval v ?e]=>e end in destruct(eval v e) as[x|] eqn:X in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(fixed_count_data st z val (n2w 44) (proj1 Mv) eq_refl ltac:(discriminate) Body) as MG end.
set(bound:=set_var (strlit "nwd") val (set_locals(locals v) z)).
change(evaluate(after_fixed_count,bound)=(Some(panSem.Return ret),last)) in Tail.
assert(Mb:mapped bound) by exact(mapped_preserved _ _ _ _ Body Mv).
assert(Pb:has_word bound(strlit "pl")pl) by(apply bind_other;[discriminate|exact Pv]).
destruct(installed_payload_upper F bound last pl ret Mb Pb Fit Tail) as(Eq & W).
split;[exact Eq|change(memory last pl=memory s pl);rewrite W;change(memory z pl=memory s pl);rewrite(f_equal fst MG:memory z=memory v);congruence].
Qed.
End Qz605.

Module Qz606.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Definition payload_split_binding:=match find_binding(strlit "txs")(function_body guestFn_decode_payload) with Some p=>p|_=>panLang.Skip end.
Example payload_split_point:prefix_target payload_split_mark [strlit "pl"] after_raw_install=Some payload_split_binding.
Proof. reflexivity. Qed.
Theorem payload_keeps_base {F}(start s t:state 64 F) pl scratch hp ret:mapped start ->
reached Qz15.entry_call start after_raw_install s ->has_word s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n pl ->heap_ptr_at s hp ->w2n pl+136<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(after_raw_install,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t pl=memory s pl.
Proof.
intros M Site Pl Sc Below H Room Fit E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(checked_prefix_path _ _ _ _ payload_split_point _ _ _ _ _ Site E) as(b & last & Path & R & Slots & Run).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
assert(Small:w2n pl+136<dimword 64) by(pose proof(w2n_lt hp);lia).
destruct(payload_kept_to_split F s pre pl scratch Ms Pl Sc Below Small ltac:(intros k Bad;contradiction) Cut) as(G & W).
pose proof(f_equal fst Data) as Mem;pose proof(f_equal snd Data) as Gl;change(memory pre=memory b) in Mem;change(globals pre=globals b) in Gl.
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite <-Gl,G;exact H).
assert(Pb:has_word b(strlit "pl")pl) by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Pl).
pose proof(path_mapped _ _ _ _ M R) as Mb.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R Run) as(vs & pc & ls & rt & val & z & last2 & Args & Look & Visit & Call & Rc & Body).
assert(Fn:FLOOKUP guest_table(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(split_ssz_body,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite(proj1 Mb) in Look;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as Eq;subst pc.
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(installed_split_prefix start st z val hp M Mb Visit Hb ltac:(lia) Call pl ltac:(lia)) as Keep end.
lazymatch type of Body with evaluate(_,?bound)=_=>assert(P:has_word bound(strlit "pl")pl) by(apply bind_other;[discriminate|exact Pb]);destruct(payload_after_split_safe F bound last2 pl ret (path_mapped _ _ _ _ M Rc) P Small Body) as(Out & End) end.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Run) as(final & Run2 & D);rewrite E in Run2;injection Run2 as <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs2 & pc2 & ls2 & rt2 & v2 & z2 & last3 & Args2 & Look2 & Call2 & Body2 & ->).
rewrite Args in Args2;injection Args2 as <-;rewrite(proj1 Mb),Look in Look2;injection Look2 as <- <- <-.
rewrite Call in Call2;injection Call2 as <- <-;rewrite Body in Body2;injection Body2 as <-.
split;[exact Out|pose proof(f_equal fst D) as Dt;change(memory t=memory last2) in Dt;rewrite Dt;rewrite End;change(memory z pl=memory s pl);rewrite Keep;change(memory b pl=memory s pl);rewrite <-Mem;exact W].
Qed.
End Qz606.

Module Qz607.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz603 Qz1ba Qzd6.
Import Qz606 Qz602 Qz601.
Theorem returned_payload_pointer {F}(start s t:state 64 F) raw pl scratch ret:mapped start ->reached Qz15.entry_call start (function_body guestFn_decode_payload) s ->
has_word s(strlit "p")raw ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n pl ->w2n pl<=w2n heap_limit ->
evaluate(function_body guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\memory t pl=panSem.Word raw.
Proof.
intros M Site P Hp Sc Below Fit E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
set(tail:=match function_body guestFn_decode_payload with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq payload_length_gate tail,s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence payload_length_gate tail s t ret eq_refl E) as(a & Gate & Rest).
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) payload_length_gate eq_refl s a _ (proj1 Ms) Gate) as Data.
assert(Sa:reached Qz15.entry_call start tail a) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Gate)]).
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ Sa Rest) as(vs & pc & ls & rt & val & z & end_ & Args & Look & Visit & Alloc & Bound & Stores).
injection Args as <-;pose proof(mapped_preserved _ _ _ _ Gate Ms) as Ma.
unfold lookup_code in Look;rewrite(proj1 Ma),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st z (n2w 136) val (proj1 Ma) eq_refl Alloc) as(h & Ptr & Room & Lim & -> & Mem & G) end.
change(heap_ptr_at a h) in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite(f_equal snd Data:globals a=globals s),Hp in Ptr;injection Ptr as <-.
specialize(Room Fit);change(w2n pl+136<=w2n(heap_next pl(n2w 136))) in Room.
lazymatch type of Stores with evaluate(_,?st)=_=>set(b:=st) in Stores,Bound end.
assert(Pl:has_word b(strlit "pl")pl) by apply bind_same.
assert(Raw:has_word b(strlit "p")raw) by(apply bind_other;[discriminate|change(has_word a(strlit "p")raw);unfold has_word;rewrite(Qz8e.framed_sound (strlit "p") payload_length_gate eq_refl _ _ _ Gate Logic.I);exact P]).
destruct(return_after_store _ _ _ _ _ _ Stores) as(u & Put & End).
pose proof(increment_eval b (strlit "pl") pl (n2w 0) Pl) as Dest;rewrite(proj1 WORD_ADD_0) in Dest.
destruct(stored_word b u _ (loc "p") pl raw Dest Raw Put) as(_ & Cell & _).
destruct(store_keeps_bindings _ _ _ _ Put) as(L & G2).
assert(Pu:has_word u(strlit "pl")pl) by(unfold has_word;rewrite L;exact Pl).
assert(Gu:globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next pl(n2w 136)))) by(rewrite G2;change(globals b) with(globals z);rewrite G;change(globals a |+ (strlit "heap_ptr",ValWord(heap_next pl(n2w 136)))=globals s |+ (strlit "heap_ptr",ValWord(heap_next pl(n2w 136))));rewrite (f_equal snd Data:globals a=globals s);reflexivity).
assert(Su:reached Qz15.entry_call start after_raw_install u) by(eapply reached_child;[exact Bound|exact(seq_right_run _ _ _ _ Put)]).
destruct(payload_keeps_base start u end_ pl scratch (heap_next pl(n2w 136)) ret M Su Pu ltac:(rewrite Gu,FLOOKUP_UPDATE;exact Sc) Below ltac:(unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;reflexivity) Room Lim End) as(Rv & W).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest) as(args2 & body2 & loc2 & sh2 & val2 & end2 & final & Args2 & Look2 & Call2 & Tail2 & ->).
injection Args2 as <-;unfold lookup_code in Look2;rewrite(proj1 Ma),alloc_lookup_fields in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst body2 loc2 sh2|discriminate Look2].
rewrite Alloc in Call2;injection Call2 as <- <-;unfold b in Stores;rewrite Stores in Tail2;injection Tail2 as <-;split;[exact Rv|change(memory end_ pl=panSem.Word raw);rewrite W;exact Cell].
Qed.
End Qz607.

Module Qz608.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz18 Qz2bf.
Lemma normal_ssz_failure_guard {F}(s t:state 64 F) g err:code s=guest_table ->
evaluate(If g (discard "ssz_fail" [panLang.Const err]) panLang.Skip,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)).
Proof.
intros C G;rewrite evaluate_eqn in G;cbn [evaluate_body] in G.
destruct(eval s g) as[[[w]| | ]|] eqn:Test in G;try discriminate G.
destruct(decide(w=n2w 0)) as[->|NZ];[exact Test|].
rewrite(bool_decide_eq_false_2 _ NZ) in G.
destruct(ordinary_call_exit _ _ _ _ _ G Logic.I) as(vs & pc & ls & rt & val & z & Args & Look & Body & _).
assert(Fn:FLOOKUP guest_table(strlit "ssz_fail")=Some([(strlit "code",One)],(function_body guestFn_ssz_fail,One))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
exfalso;eapply ssz_failure_never_returns;exact Body.
Qed.
Lemma offset_end_cell {F}(s t:state 64 F) offs fixed ret:code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->
evaluate(offset_end,s)=(Some(panSem.Return ret),t) ->memory s offs=panSem.Word fixed.
Proof.
intros C O Fv E.
set(g:=Cmp NotEqual (panLang.Load One(loc "offs"))(loc "fixed"):exp 64).
change(evaluate(Seq(If g(discard "ssz_fail"[panLang.Const(n2w 12)]) panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence (If g(discard "ssz_fail"[panLang.Const(n2w 12)]) panLang.Skip) _ _ _ _ eq_refl E) as(u & Gate & _).
pose proof(normal_ssz_failure_guard _ _ _ _ C Gate) as Test.
destruct(eval s(panLang.Load One(loc "offs"))) as[[[w]| | ]|] eqn:Read.
2-4:change(match eval s(panLang.Load One(loc "offs")) with Some(Val(Word w))=>match eval s(loc "fixed") with Some(Val(Word y))=>Some(ValWord(if word_cmp NotEqual w y then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(ValWord(n2w 0:word 64))) in Test;rewrite Read in Test;discriminate Test.
- pose proof(unequal_guard_false s _ _ _ Read Test) as Eq;change(has_word s(strlit "fixed")w) in Eq;unfold has_word in Eq,Fv;rewrite Fv in Eq;injection Eq as <-.
exact(read_cell_word s (loc "offs") offs fixed O Read).
Qed.
Import Qz343 Qzc7.
Definition checked_offset_loop:=While (Cmp Less(loc "i")(loc "n")) offset_step.
Theorem checked_first_ssz_offset {F}(s t:state 64 F) offs fixed n ret:code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->has_word s(strlit "n")n ->n<>n2w 0 ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->memory s offs=panSem.Word fixed.
Proof.
intros C O Fix N NZ E.
change(evaluate(Seq offset_prefix (Dec(strlit "i") One(panLang.Const(n2w 0))(Seq checked_offset_loop offset_end)),s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(offset_prefix,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn [evaluate_body eval loc];rewrite N;cbn [word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E) as(v & last & Init & Run & _).
set(en:=set_var(strlit "i") v s) in Run.
assert(No:@return_spec F (fun _=>False) checked_offset_loop) by(apply while_return_spec;intros a b w R;exact(ordinary_or_raise_sound offset_step eq_refl _ _ _ R)).
destruct(seq_return_after _ _ _ _ _ No Run) as(u & Loop & Tail).
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop) C)).
assert(Still:forall k,Qz8e.framed k checked_offset_loop=true ->FLOOKUP(locals u)k=FLOOKUP(locals en)k) by(intros k Q;exact(Qz8e.framed_sound _ _ Q _ _ _ Loop Logic.I)).
assert(Ou:has_word u(strlit "offs")offs) by(unfold has_word;rewrite Still by reflexivity;apply bind_other;[discriminate|exact O]).
assert(Fu:has_word u(strlit "fixed")fixed) by(unfold has_word;rewrite Still by reflexivity;apply bind_other;[discriminate|exact Fix]).
pose proof(offset_end_cell _ _ _ _ _ Cu Ou Fu Tail) as Cell.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) checked_offset_loop eq_refl en u _ C Loop) as Data.
rewrite(f_equal fst Data:memory u=memory s) in Cell;exact Cell.
Qed.
End Qz608.

Module Qz609.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz18 Qz2bf.
Import Qz608.
Definition range_guard:exp 64:=Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Lower(loc "o")(loc "fixed");Cmp Lower(loc "len")(loc "o")]).
Lemma passed_offset_range {F}(s:state 64 F) o fixed len:has_word s(strlit "o")o ->has_word s(strlit "fixed")fixed ->
has_word s(strlit "len")len ->eval s range_guard=Some(ValWord(n2w 0)) ->w2n fixed<=w2n o<=w2n len.
Proof.
intros O Fix L Test;cbn [range_guard loc eval extra.OPT_MMAP] in Test;rewrite O,Fix,L in Test;cbn [ValWord word_cmp] in Test;rewrite !word_lo_w2n in Test.
destruct(N.ltb_spec(w2n o)(w2n fixed)),(N.ltb_spec(w2n len)(w2n o));try discriminate Test;lia.
Qed.
Definition after_offset_range:=match offset_step with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Theorem checked_offset_row {F}(s t:state 64 F) offs i fixed len:code s=guest_table ->has_word s(strlit "offs")offs ->
has_word s(strlit "i")i ->has_word s(strlit "fixed")fixed ->has_word s(strlit "len")len ->
evaluate(offset_step,s)=(None,t) ->exists o,memory s(indexed_word offs i 8)=panSem.Word o /\w2n fixed<=w2n o<=w2n len.
Proof.
intros C O I Fix L E.
change(evaluate(Dec(strlit "o") One (panLang.Load One(indexed_address(strlit "offs")(strlit "i")8))(Seq(If range_guard(discard "ssz_fail"[panLang.Const(n2w 10)]) panLang.Skip)after_offset_range),s)=(None,t)) in E.
destruct(normal_decl _ _ _ _ _ _ E) as(v & last & Read & Run & _).
destruct(scalar_load_word _ _ _ Read) as(o & ->);pose proof(indexed_eval _ _ _ _ _ 8 O I) as Addr.
destruct(seq_done _ _ _ _ Run) as(u & Gate & _).
set(en:=set_var(strlit "o")(ValWord o)s) in Gate.
pose proof(normal_ssz_failure_guard en u range_guard (n2w 10) C Gate) as Good.
assert(Fen:has_word en(strlit "fixed")fixed) by(apply bind_other;[discriminate|exact Fix]).
assert(Len:has_word en(strlit "len")len) by(apply bind_other;[discriminate|exact L]).
exists o;split;[exact(read_cell_word _ _ _ _ Addr Read)|exact(passed_offset_range en o fixed len ltac:(apply bind_same) Fen Len Good)].
Qed.
End Qz609.

Module Qz60a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz18 Qz2bf.
Import Qz608.
Import Qz609 Qz343 Qzc7.
Lemma offset_guard_value {F}(s:state 64 F) j n:has_word s(strlit "i")(n2w j) ->has_word s(strlit "n")(n2w n) ->
j<=n ->n<1073741824 ->eval s (Cmp Less(loc "i")(loc "n"))=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I C Le Small;cbn [loc eval];rewrite I,C;cbn [ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64) with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec (Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Definition offset_in_range {F}(s:state 64 F) (offs fixed len:word 64) k:=exists o,memory s(indexed_word offs(n2w k)8)=panSem.Word o /\w2n fixed<=w2n o<=w2n len.
Theorem offset_loop_ranges {F} offs fixed len n k:forall j(s t:state 64 F),code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->has_word s(strlit "len")len ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "i")(n2w j) ->j<=k<n ->n<1073741824 ->evaluate(checked_offset_loop,s)=(None,t) ->offset_in_range s offs fixed len k.
Proof.
intros j s;remember(clock s) as fuel;revert j s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros j s -> t C O Fix L N I Bounds Small Run.
unfold checked_offset_loop in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(offset_guard_value s j n I N ltac:(lia) Small),(proj2(N.ltb_lt j n) ltac:(lia)) in Run.
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(offset_step,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(ordinary_or_raise_sound offset_step eq_refl _ _ _ Row) as Flow;destruct r;try discriminate Run;contradiction. }
destruct(N.eq_dec j k) as[->|Later];[exact(checked_offset_row (dec_clock s) u offs (n2w k) fixed len C O I Fix L Row)|].
assert(Stay:forall key,Qz8e.framed key offset_step=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) by(intros key Q;exact(Qz8e.framed_sound _ _ Q _ _ _ Row Logic.I)).
assert(Id:has_word u(strlit "i")(n2w(j+1))) by(pose proof(nested_stride_sound (strlit "i") offset_step 1 eq_refl (dec_clock s) _ I) as Inc;rewrite Row,word_add_n2w in Inc;exact Inc).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Row) C)).
assert(Transfer:forall key w,Qz8e.framed key offset_step=true ->has_word s key w ->has_word u key w) by(intros key w Frame;unfold has_word;rewrite(Stay key Frame);auto).
destruct(IH(clock u) ltac:(lia) (j+1) u eq_refl t Cu (Transfer (strlit "offs") _ eq_refl O) (Transfer (strlit "fixed") _ eq_refl Fix) (Transfer (strlit "len") _ eq_refl L) (Transfer (strlit "n") _ eq_refl N) Id ltac:(lia) Small Run) as(o & Read & Range).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) offset_step eq_refl (dec_clock s) u _ C Row) as D;exists o;split;[rewrite <-(f_equal fst D:memory u=memory s);exact Read|exact Range].
Qed.
End Qz60a.

Module Qz60b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz18 Qz2bf.
Import Qz608.
Import Qz609 Qz343 Qzc7.
Import Qz60a.
Theorem installed_ssz_offset_range {F}(s t:state 64 F) offs fixed len n k ret:code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->has_word s(strlit "len")len ->has_word s(strlit "n")(n2w n) ->k<n ->n<1073741824 ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->offset_in_range s offs fixed len k.
Proof.
intros C O Fix L N K Small E.
assert(NZ:(n2w n:word 64)<>n2w 0) by(intro Eq;apply(f_equal w2n) in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0) in Eq;lia).
change(evaluate(Seq offset_prefix (Dec(strlit "i") One(panLang.Const(n2w 0))(Seq checked_offset_loop offset_end)),s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(offset_prefix,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn [evaluate_body eval loc];rewrite N;cbn [word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E) as(v & last & Init & Run & _).
set(en:=set_var(strlit "i") v s) in Run.
assert(No:@return_spec F (fun _=>False) checked_offset_loop) by(apply while_return_spec;intros a b w R;exact(ordinary_or_raise_sound offset_step eq_refl _ _ _ R)).
destruct(seq_return_after _ _ _ _ _ No Run) as(u & Loop & Tail).
injection Init as <-.
assert(Pass:forall key w,key<>strlit "i" ->has_word s key w ->has_word (set_var(strlit "i")(ValWord(n2w 0))s) key w) by(intros key w Ne H;apply bind_other;congruence).
exact(offset_loop_ranges offs fixed len n k 0 en u C (Pass (strlit "offs") offs ltac:(discriminate) O) (Pass (strlit "fixed") fixed ltac:(discriminate) Fix) (Pass (strlit "len") len ltac:(discriminate) L) (Pass (strlit "n") (n2w n) ltac:(discriminate) N) ltac:(apply bind_same) ltac:(lia) Small Loop).
Qed.
Theorem first_ssz_slice_fits {F}(s t:state 64 F) offs fixed len n ret (base high:word 64):code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->has_word s(strlit "len")len ->has_word s(strlit "n")(n2w n) ->1<n<1073741824 ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->w2n base+w2n len<=w2n high ->
exists lo hi,memory s offs=panSem.Word lo /\memory s(offs+n2w 8)%w=panSem.Word hi /\lo=fixed /\
w2n(base+lo)%w+w2n(hi-lo)%w<=w2n high.
Proof.
intros C O Fix L N Count E Fit.
assert(NZ:(n2w n:word 64)<>n2w 0) by(intro Eq;apply(f_equal w2n) in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0) in Eq;lia).
pose proof(checked_first_ssz_offset s t offs fixed (n2w n) ret C O Fix N NZ E) as First.
destruct(installed_ssz_offset_range s t offs fixed len n 1 ret C O Fix L N ltac:(lia) ltac:(lia) E) as(hi & Read & Range).
exists fixed,hi;split;[exact First|];split;[exact Read|];split;[reflexivity|].
rewrite word_sub_w2n by(apply WORD_LS;lia);unfold word_add;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt high);lia);lia.
Qed.
End Qz60b.

Module Qz60c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz18 Qz2bf.
Import Qz608.
Import Qz609 Qz343 Qzc7.
Import Qz60a.
Import Qz60b.
Theorem checked_slice_at_caller {F}(s t:state 64 F) args offs fixed len n (base high:word 64):code s=guest_table ->
extra.OPT_MMAP(eval s)args=Some[ValWord offs;ValWord(n2w n);ValWord fixed;ValWord len] ->1<n<1073741824 ->
evaluate(discard "ssz_check_offsets" args,s)=(None,t) ->w2n base+w2n len<=w2n high ->
exists hi,memory t offs=panSem.Word fixed /\memory t(offs+n2w 8)%w=panSem.Word hi /\w2n(base+fixed)%w+w2n(hi-fixed)%w<=w2n high.
Proof.
intros C A Count Run Fit;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
rewrite A in Args;injection Args as <-;unfold lookup_code in Look;rewrite C,offsets_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls sh|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x) in * end.
destruct(first_ssz_slice_fits en z offs fixed len n val base high C eq_refl eq_refl eq_refl eq_refl Count Call Fit) as(lo & hi & First & Second & -> & Bound).
pose proof(ssz_offsets_data en z _ C Call) as Data;exists hi;change(memory z offs=panSem.Word fixed /\memory z(offs+n2w 8)%w=panSem.Word hi /\w2n(base+fixed)%w+w2n(hi-fixed)%w<=w2n high);rewrite(f_equal fst Data:memory z=memory en);tauto.
Qed.
End Qz60c.

Module Qz60d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Definition payload_args:list(exp 64):=[Op Add [loc "np";loc "o_pl"];Op Sub [loc "o_vh";loc "o_pl"]].
Definition install_payload:=panLang.Store(increment(strlit "si")(n2w 0))(loc "pl").
Definition input_fields:=match find_binding(strlit "pl")(function_body guestFn_decode_stateless_input) with Some(DecCall _ _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.
Definition input_payload_binding:=DecCall(strlit "pl") One (strlit "decode_payload") payload_args (Seq install_payload input_fields).
End Qz60d.

Module Qz60e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Definition payload_offsets_site:=match prefix_target (fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "o_rq")|_=>false end) [] (function_body guestFn_decode_stateless_input) with Some(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition request_offset_prefix:=before_mark(binding_name "pl")payload_offsets_site.
Definition put_offset off key:=panLang.Store(offset_destination off)(Var Local key).
Definition check_request_offsets:=discard "ssz_check_offsets"[Var Global(strlit "ssz_offs");panLang.Const(n2w 3);panLang.Const(n2w 44);loc "nlen"].
Lemma request_table_shape:request_offset_prefix=Seq(put_offset 0(strlit "o_pl"))(Seq(put_offset 8(strlit "o_vh"))(Seq(put_offset 16(strlit "o_rq"))(Seq check_request_offsets panLang.Skip))).
Proof. reflexivity. Qed.
Lemma put_table_word {F}(s t:state 64 F) off key scratch w:
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->has_word s key w ->evaluate(put_offset off key,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\memory t(scratch+n2w off)%w=panSem.Word w /\
(forall a,a<>(scratch+n2w off)%w ->memory t a=memory s a).
Proof.
intros Sc V Put;assert(A:eval s(offset_destination off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold offset_destination;destruct(N.eqb_spec off 0) as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn [eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(store_keeps_bindings _ _ _ _ Put) as(L & G);destruct(stored_word s t _ (Var Local key) _ _ A V Put) as(_ & Read & Other);tauto.
Qed.
Theorem checked_request_payload {F}(s t:state 64 F) scratch lo hi rq n base (limit:word 64):
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word s(strlit "o_pl")lo ->has_word s(strlit "o_vh")hi ->has_word s(strlit "o_rq")rq ->has_word s(strlit "nlen")n ->
w2n scratch+16<dimword 64 ->w2n base+w2n n<=w2n limit ->
evaluate(request_offset_prefix,s)=(None,t) ->lo=n2w 44 /\w2n(base+lo)%w+w2n(hi-lo)%w<=w2n limit.
Proof.
intros C Sc Lo Hi Rq Len Room Fits E;rewrite request_table_shape in E.
destruct(seq_done _ _ _ _ E) as(a & S0 & T0);destruct(seq_done _ _ _ _ T0) as(b & S1 & T1);destruct(seq_done _ _ _ _ T1) as(c & S2 & T2);destruct(seq_done _ _ _ _ T2) as(d & Check & _).
destruct(put_table_word _ _ _ _ _ _ Sc Lo S0) as(La & Ga & Wa & _);rewrite(proj1 WORD_ADD_0) in Wa.
destruct(put_table_word a b 8 (strlit "o_vh") scratch hi ltac:(rewrite Ga;exact Sc) ltac:(unfold has_word;rewrite La;exact Hi) S1) as(Lb & Gb & Wb & B).
destruct(put_table_word b c 16 (strlit "o_rq") scratch rq ltac:(rewrite Gb,Ga;exact Sc) ltac:(unfold has_word;rewrite Lb,La;exact Rq) S2) as(Lc & Gc & Wc & D).
assert(A8:w2n(scratch+n2w 8)%w=w2n scratch+8) by(apply frame_slot_offset;lia).
assert(A16:w2n(scratch+n2w 16)%w=w2n scratch+16) by(apply frame_slot_offset;lia).
assert(R0:memory c scratch=panSem.Word lo) by(rewrite D,B by(intro Eq;apply(f_equal w2n) in Eq;lia);exact Wa).
assert(R8:memory c(scratch+n2w 8)%w=panSem.Word hi) by(rewrite D by(intro Eq;apply(f_equal w2n) in Eq;lia);exact Wb).
assert(Cc:code c=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ S2),(evaluate_code_invariant _ _ _ _ S1),(evaluate_code_invariant _ _ _ _ S0);exact C).
assert(Args:extra.OPT_MMAP(eval c)[Var Global(strlit "ssz_offs");panLang.Const(n2w 3);panLang.Const(n2w 44);loc "nlen"]=Some[ValWord scratch;ValWord(n2w 3);ValWord(n2w 44);ValWord n]) by(cbn [extra.OPT_MMAP eval loc];rewrite Gc,Gb,Ga,Sc,Lc,Lb,La,Len;reflexivity).
destruct(checked_slice_at_caller c d _ scratch (n2w 44) n 3 base limit Cc Args ltac:(lia) Check Fits) as(vh & X & Y & Bound).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) check_request_offsets eq_refl c d _ Cc Check) as Data.
rewrite(f_equal fst Data:memory d=memory c),R0 in X;injection X as ->;rewrite(f_equal fst Data:memory d=memory c),R8 in Y;injection Y as <-;auto.
Qed.
End Qz60e.

Module Qz60f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Definition request_keys:=map strlit ["si";"np";"o_pl";"o_vh"].
Lemma payload_after_offset_check:prefix_target(binding_name "pl")request_keys payload_offsets_site=Some input_payload_binding.
Proof. reflexivity. Qed.
End Qz60f.

Module Qz610.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Definition request_payload_declarations:=match prefix_target (fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "o_pl")|_=>false end) [] (function_body guestFn_decode_stateless_input) with Some p=>p|_=>panLang.Skip end.
End Qz610.

Module Qz611.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz610.
Definition request_coordinates:=match prefix_target (fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "np")|_=>false end) [] (function_body guestFn_decode_stateless_input) with Some p=>p|_=>panLang.Skip end.
Definition request_minimum:=If(Cmp Lower(loc "nlen")(panLang.Const(n2w 44)))(discard "ssz_fail"[panLang.Const(n2w 81)])panLang.Skip.
End Qz611.

Module Qz612.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Definition input_record_allocation:=match find_binding(strlit "si")(function_body guestFn_decode_stateless_input) with Some q=>q|_=>panLang.Skip end.
End Qz612.

Module Qz613.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Definition outer_offset_site:=checked_suffix "ssz_check_offsets"(function_body guestFn_decode_stateless_input).
Definition outer_check:=discard "ssz_check_offsets"[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"].
Definition outer_bindings:=match outer_offset_site with Seq _ q=>q|_=>panLang.Skip end.
End Qz613.

Module Qz614.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Local Definition input_decoder:=function_body guestFn_decode_stateless_input.
Fixpoint skip_input_prefix (j:nat)(p:prog 64):prog 64:=match j,p with S k,Seq _ q=>skip_input_prefix k q|_,_=>p end.
Definition input_prefix_tail j:=skip_input_prefix j input_decoder.
Definition input_prefix_command j:=match input_prefix_tail j with Seq x _=>x|_=>panLang.Skip end.
Lemma passed_ssz_guard_state {F}(s t:state 64 F) g e:code s=guest_table ->evaluate(If g(discard "ssz_fail"[panLang.Const e])panLang.Skip,s)=(None,t) ->
eval s g=Some(ValWord(n2w 0)) /\t=s.
Proof.
intros C E;pose proof(normal_ssz_failure_guard s t g e C E) as G;split;[exact G|];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;change(evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;injection E;auto.
Qed.
End Qz614.

Module Qz615.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qz138 Qz11a Qz121 Qz19 Qz120 Qzb Qz99 Qzc7 Qz137 Qzbf Qz9b Qzd Qzf Qzb0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz139 Qz257 Qz30b Qz96.
Lemma input_copy_globals {F}(s t:state 64 F) ret key:code s=guest_table ->evaluate(copy_tail,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E;exact(run_keeps_key key (fun _=>false)(no_callees_checked key)(copy_tail,s) C eq_refl _ _ E). Qed.
Theorem input_reservation input base (s t:state 64 HostMemory) ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(blob,s)=(Some(panSem.Return ret),t) ->
let next:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
ret=panSem.RStruct[ValWord base;ValWord(n2w(LENGTH input))] /\guest_input_length input<=copy_limit /\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\
w2n base+guest_input_length input+8<=w2n next /\w2n next<=w2n heap_limit /\
FLOOKUP(globals t)(strlit "ssz_offs")=FLOOKUP(globals s)(strlit "ssz_offs").
Proof.
intros C Hp BaseFit Align Oracle Host Domain E;cbv zeta.
destruct(returned_input_blob input base s t ret C Hp Align Oracle Host Domain E) as(Result & Size & _).
split;[exact Result|];split;[exact Size|].
destruct(returned_decl _ _ _ _ _ _ _ E) as (len & fin & [= <-] & Main & ->).
lazymatch type of Main with evaluate(_,?a)=_=>set(start:=a) in * end.
destruct(seq_return_after _ _ start fin ret (shared_read_no_return _ _ _) Main) as (u & LengthRead & Guard).
assert(D:sh_memaddrs start (n2w(inputStart+8))) by (change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact length_domain).
destruct(host_length_load input Local (strlit "len") start Oracle Host D) as (read & Read & ->).
rewrite evaluate_eqn in LengthRead;cbn [evaluate_body eval lookup_kvar] in LengthRead.
assert(Z:has_word start(strlit "len")(n2w 0)) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in LengthRead;change(sh_mem_load Local (strlit "len") (n2w(inputStart+8)) 0 start=(None,u)) in LengthRead;rewrite Read in LengthRead;injection LengthRead as <-.
lazymatch type of Guard with evaluate(_,?a)=_=>set(after:=a) in * end.
apply after_trap_guard in Guard;[destruct Guard as [_ Bind]|exact C].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Bind) as (vs & pc & ls & sh & val & mid & last & Args & L & Run & Tail & ->).
assert(Len:has_word after(strlit "len")(n2w(LENGTH input))) by (unfold after,has_word;cbn [set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(extra.OPT_MMAP(eval after)[increment(strlit "len")(n2w 8)]=Some vs) in Args;cbn [extra.OPT_MMAP] in Args;rewrite(increment_eval after _ _ (n2w 8) Len) in Args;injection Args as <-.
unfold lookup_code in L;rewrite (C:code after=guest_table),alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(Narg:has_word entry(strlit "n")(n2w(LENGTH input)+n2w 8)%w) by (unfold entry,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return entry mid _ _ C Narg Run) as (p & At & Space & Ceiling & -> & _ & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p)) in At;rewrite Hp in At;injection At as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in * end.
assert(Cm:code cont=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Run) C)).
assert(Obs:forall key,FLOOKUP(globals last)key=FLOOKUP(globals mid)key) by(intro key;exact(input_copy_globals cont last ret key Cm Tail)).
change(w2n(n2w(LENGTH input):word 64)<=134217712) in Size.
specialize(Space BaseFit);rewrite frame_slot_offset in Space by(change(dimword 64) with 18446744073709551616;lia).
split;[change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(heap_next base(n2w(LENGTH input)+n2w 8)%w)));rewrite Obs,G,FLOOKUP_UPDATE;reflexivity|].
split;[unfold guest_input_length;lia|];split;[exact Ceiling|].
change(FLOOKUP(globals last)(strlit "ssz_offs")=FLOOKUP(globals s)(strlit "ssz_offs"));rewrite Obs,G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz615.

Module Qz616.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb Qz1e Qz96 Qzb0 Qzc0 Qz8a Qz12c Qz99 Qz1d1 Qz603 Qz605 Qz270 Qz5f4 Qz1d4 Qzc4 Qz9d Qz197 Qz1dd Qz22.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition prior_record_words key size(p:prog 64):=forall F(s t:state 64 F) ptr a ret,
mapped s ->has_word s key ptr ->w2n ptr+size<dimword 64 ->w2n a<w2n ptr ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma prior_return key size e:prior_record_words key size(panLang.Return e).
Proof. intros F s t ptr a ret M P Fit Before E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _ <-;reflexivity. Qed.
Lemma prior_field_store key size off e q:off<size ->prior_record_words key size q ->
prior_record_words key size(Seq(panLang.Store(increment key(n2w off))e)q).
Proof.
intros Off Tail F s t ptr a ret M P Fit Before E;destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Run).
assert(Pu:has_word u key ptr) by(unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact P).
rewrite(Tail F u t ptr a ret (mapped_preserved _ _ _ _ Put M) Pu Fit Before Run).
apply(store_above s u (increment key(n2w off)) e _ (w2n ptr) M (increment_eval _ _ _ _ P));[rewrite frame_slot_offset by lia;lia|exact Put|exact Before].
Qed.
Lemma prior_declare key size k sh e q:k<>key ->prior_record_words key size q ->prior_record_words key size(Dec k sh e q).
Proof.
intros Diff Tail F s t ptr a ret M P Fit Before E;destruct(returned_decl _ _ _ _ _ _ _ E) as(v & u & _ & Run & ->).
exact(Tail F (set_var k v s) u ptr a ret M (bind_other _ _ _ _ _ Diff P) Fit Before Run).
Qed.
Lemma prior_fixed_count key size k e sz lim q:k<>key ->sz<>n2w 0 ->prior_record_words key size q ->
prior_record_words key size(DecCall k One(strlit "ssz_fixed_list_count")[e;panLang.Const sz;panLang.Const lim]q).
Proof.
intros Diff NZ Tail F s t ptr a ret M P Fit Before E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP] in Args;destruct(eval s e) as[v|] eqn:V in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(fixed_count_data st z val sz (proj1 M) eq_refl NZ Call) as Clean end.
lazymatch type of Run with evaluate(_,?st)=_=>pose proof(Tail F st last ptr a ret (mapped_preserved _ _ _ _ Call M) (bind_other _ _ _ _ _ Diff P) Fit Before Run) as W end.
exact(eq_trans W(f_equal(fun obs=>fst obs a)Clean)).
Qed.
Definition request_record_fields:=match find_binding(strlit "rq")(function_body guestFn_decode_requests) with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem request_fields_protect_earlier:prior_record_words(strlit "rq")80 request_record_fields.
Proof. repeat first[apply prior_declare;[discriminate|]|apply prior_fixed_count;[discriminate|discriminate|]|apply prior_field_store;[lia|]|apply prior_return]. Qed.
End Qz616.

Module Qz617.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qzd6 Qz1ba.
Definition scratch_index:exp 64:=Op Add[Var Global(strlit "ssz_offs");Panop Mul[loc "i";panLang.Const(n2w 8)]].
Definition scratch_row args:=Seq(panLang.Store scratch_index(Op Or args))(panLang.Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Lemma scratch_row_frame {F} args (s t:state 64 F) scratch a j:
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->has_word s(strlit "i")(n2w j) ->w2n scratch+8*j<w2n a ->
evaluate(scratch_row args,s)=(None,t) ->
memory t a=memory s a /\globals t=globals s /\has_word t(strlit "i")(n2w(j+1)).
Proof.
intros Sc I Before Run;destruct(seq_done _ _ _ _ Run) as(u & Put & Assign).
assert(Addr:eval s scratch_index=Some(ValWord(scratch+n2w(j*8))%w)).
{ cbn [scratch_index loc eval extra.OPT_MMAP];rewrite Sc,I;change(Some(ValWord(scratch+(n2w j*n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w(j*8))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
destruct(stored_value _ _ _ _ Put) as(v & V);destruct(op_returns_word _ _ _ _ V) as(w & ->).
assert(Diff:a<>(scratch+n2w(j*8))%w) by(intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt a);lia);lia).
pose proof(store_scalar_other s u _ _ _ _ Addr V Put a Diff) as Safe.
destruct(store_keeps_bindings _ _ _ _ Put) as(L & G).
assert(Iu:has_word u(strlit "i")(n2w j)) by(unfold has_word;rewrite L;exact I).
destruct(assignment_state _ _ _ _ Assign) as(v & V1 & ->);rewrite(increment_eval _ _ _ _ Iu),word_add_n2w in V1;injection V1 as <-.
split;[exact Safe|];split;[exact G|apply bind_same].
Qed.
Lemma scratch_guard_value {F}(s:state 64 F) j n:has_word s(strlit "i")(n2w j) ->
j<=n ->n<1073741824 ->eval s (Cmp Less(loc "i")(panLang.Const(n2w n)))=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I Le Small;cbn [loc eval];rewrite I;cbn [ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64) with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec (Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem scratch_scan_frame {F} args n scratch a:forall j(s t:state 64 F),
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->has_word s(strlit "i")(n2w j) ->
j<=n ->n<1073741824 ->w2n scratch+8*n<=w2n a ->
evaluate(While(Cmp Less(loc "i")(panLang.Const(n2w n)))(scratch_row args),s)=(None,t) ->
memory t a=memory s a /\globals t=globals s.
Proof.
intros j s;remember(clock s) as fuel;revert j s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros j s -> t Sc I J Small Fit Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(scratch_guard_value s j n I J Small) in Run.
destruct(N.ltb_spec j n) as[Next|Done] in Run;[|cbn in Run;injection Run as <-;auto].
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(scratch_row args,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(byte_flow_sound (scratch_row args) eq_refl _ _ _ Row) as Flow;destruct r;try discriminate Run;contradiction. }
destruct(scratch_row_frame args (dec_clock s) u scratch a j Sc I ltac:(lia) Row) as(Mem & G & Iu).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
destruct(IH (clock u) ltac:(lia) (j+1) u eq_refl t ltac:(rewrite G;exact Sc) Iu ltac:(lia) Small Fit Run) as(Mt & Gt).
split;[exact(eq_trans Mt Mem)|exact(eq_trans Gt G)].
Qed.
End Qz617.

Module Qz618.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qzd6 Qz1ba.
Import list.
Definition local_shapes {F}(s:state 64 F)(ctx:list(mlstring*shape)):=forall k sh,ALOOKUP ctx k=Some sh ->
forall v,FLOOKUP(locals s)k=Some v ->shape_of v=sh.
Lemma extend_local_shapes {F}(s:state 64 F) ctx k v sh:local_shapes s ctx ->shape_of v=sh ->
local_shapes(set_var k v s)((k,sh)::ctx).
Proof.
intros Prev Shape key expected Look val Read;cbn [ALOOKUP] in Look;cbn [set_var set_locals locals] in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(decide(k=key)) as[->|Apart].
- injection Read as <-;injection Look as <-;exact Shape.
- exact(Prev key expected Look val Read).
Qed.
Definition scalar_source ctx(e:exp 64):=forall F(s:state 64 F) v,local_shapes s ctx ->eval s e=Some v ->exists w,v=Val w.
Lemma scalar_operation ctx op args:scalar_source ctx(Op op args).
Proof. intros F s v _ V;destruct(op_returns_word _ _ _ _ V) as(w & ->);eexists;reflexivity. Qed.
Lemma scalar_slot ctx k:ALOOKUP ctx k=Some One ->scalar_source ctx(Var Local k).
Proof. intros K F s v T V;pose proof(T k One K v V) as S;destruct v;[eauto|discriminate S|discriminate S]. Qed.
Lemma scalar_pair_field ctx k j:j<2 ->ALOOKUP ctx k=Some(Comb[One;One]) ->scalar_source ctx(RField j(Var Local k)).
Proof.
intros J K F s v T V;cbn [eval] in V;destruct(FLOOKUP(locals s)k) as[x|] eqn:X in V;[|discriminate V].
pose proof(T k _ K x X) as Shape;destruct x as[w|vs|nm fs];try discriminate Shape.
destruct vs as[|v0 [|v1 vs]];try discriminate Shape;destruct vs;try discriminate Shape;cbn [shape_of MAP] in Shape;injection Shape as S0 S1.
assert(J2:j=0 \/ j=1) by lia;destruct J2 as[->| ->];injection V as <-.
- destruct v0;[eauto|discriminate S0|discriminate S0].
- destruct v1;[eauto|discriminate S1|discriminate S1].
Qed.
End Qz618.

Module Qz619.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Definition decoder_heap_leaf name:=allocator_only name || preserves_key(strlit "heap_ptr") 3 name.
Lemma decoder_heap_leaf_sound {F} floor:@credit_env(allocated_through floor) F decoder_heap_leaf.
Proof.
intros f Test;apply Bool.orb_true_iff in Test as[Alloc|Frame];[exact(allocator_heap_floor floor f Alloc)|].
intros vs p ls sh Look s t v M (hp & H & Limits) E;exists hp;split;[|exact Limits].
rewrite(preserves_key_sound (strlit "heap_ptr") 3 f Frame vs p ls sh Look (set_locals ls s) t _ (proj1 M) E);exact H.
Qed.
Definition decoder_helpers:=map strlit ["trap_with";"udivmod";"ssz_fail";"ssz_check_offsets";"ssz_fixed_list_count";"ssz_split_var_list";"decode_bytes_list";"decode_requests";"decode_payload"].
Definition decoder_heap_table:=fold_left add_arena_routine decoder_helpers decoder_heap_leaf.
Lemma decoder_heap_sound {F} floor:@credit_env(allocated_through floor) F decoder_heap_table.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through floor) F)
(@extend_credit_env (allocated_through floor)(unrelated_heap_floor floor) F) decoder_helpers decoder_heap_leaf (decoder_heap_leaf_sound floor)). Qed.
End Qz619.

Module Qz61a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Definition bytes_list_tail:=match function_body guestFn_decode_bytes_list with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
End Qz61a.

Module Qz61b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz603 Qz1ba Qzd6.
Import Qz606 Qz602 Qz601.
Import Qz616 Qz617 Qz614 Qz608 Qz343 Qzc7.
Definition request_data:=function_body guestFn_decode_requests.
Definition request_initial_guard:=match request_data with Seq g _=>g|_=>panLang.Skip end.
Definition request_body:=match request_data with Seq _ q=>q|_=>panLang.Skip end.
Definition request_loop:=match request_body with Dec _ _ _ (Seq l _)=>l|_=>panLang.Skip end.
Definition request_row_args:=match request_loop with While _ (Seq (panLang.Store _ (Op Or args)) _)=>args|_=>[] end.
Definition request_offsets_call:=match request_body with Dec _ _ _ (Seq _ (Seq c _))=>c|_=>panLang.Skip end.
Definition allocate_requests:=DecCall(strlit "rq") One (strlit "alloc")[panLang.Const(n2w 80)]request_record_fields.
Lemma request_allocation_frame {F}(s t:state 64 F) ret a hp:mapped s ->heap_ptr_at s hp ->w2n a<w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(allocate_requests,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Hp Earlier Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Alloc & Tail & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 80) val (proj1 M) eq_refl Alloc) as(p & Ptr & Room & Cap & -> & Mem & G);pose proof(mapped_preserved _ _ _ _ Alloc (M:mapped en)) as Mz end.
change(heap_ptr_at s p) in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-;specialize(Room Fit);change(w2n hp+80<=w2n(heap_next hp(n2w 80))) in Room.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(request_fields_protect_earlier F en last hp a ret Mz ltac:(apply bind_same) ltac:(pose proof(w2n_lt(heap_next hp(n2w 80)));lia) Earlier Tail) as W end.
change(memory last a=memory s a);rewrite W;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Theorem request_decoder_frame {F}(s t:state 64 F) scratch hp a ret:mapped s ->heap_ptr_at s hp ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n a ->w2n a<w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(request_data,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M H Sc Low Earlier Fit E;destruct(returning_sequence request_initial_guard request_body s t ret eq_refl E) as(b & Gate & Rest).
destruct(passed_ssz_guard_state s b _ _ (proj1 M) Gate) as(_ & ->).
destruct(returned_decl _ _ _ _ _ _ _ Rest) as(v & last & Init & Run & ->);injection Init as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s) in Run.
assert(No:@return_spec F (fun _=>False) request_loop) by(apply while_return_spec;intros x y v Run0;exact(ordinary_or_raise_sound (scratch_row request_row_args) eq_refl _ _ _ Run0)).
destruct(seq_return_after request_loop (Seq request_offsets_call allocate_requests) en last ret No Run) as(u & Scan & Rest2).
destruct(scratch_scan_frame request_row_args 5 scratch a 0 en u Sc ltac:(apply bind_same) ltac:(lia) ltac:(lia) Low Scan) as(W & Gu).
pose proof(mapped_preserved _ _ _ _ Scan (M:mapped en)) as Mu.
destruct(returning_sequence request_offsets_call allocate_requests u last ret eq_refl Rest2) as(z & Check & Alloc).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 4) request_offsets_call eq_refl u z _ (proj1 Mu) Check) as Read.
assert(Hz:heap_ptr_at z hp) by(unfold heap_ptr_at;rewrite(f_equal snd Read:globals z=globals u),Gu;exact H).
pose proof(request_allocation_frame z last ret a hp (mapped_preserved _ _ _ _ Check Mu) Hz Earlier Fit Alloc) as Result.
change(memory last a=memory s a);rewrite Result,(f_equal fst Read:memory z=memory u);exact W.
Qed.
End Qz61b.

Module Qz61c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz603 Qz1ba Qzd6.
Import Qz606 Qz602 Qz601.
Import Qz616 Qz617 Qz614 Qz608 Qz343 Qzc7.
Import Qz618 Qz619 Qz61a Qz61b.
Definition input_word_layout {F}(s:state 64 F) (si a scratch:word 64) ctx:=has_word s(strlit "si")si /\local_shapes s ctx /\
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\allocated_through(w2n a+8)(globals s).
Definition input_tail_frame first ctx (p:prog 64):=forall F(start s t:state 64 F) si a scratch ret,
mapped start ->reached Qz15.entry_call start p s ->input_word_layout s si a scratch ctx ->
w2n si+96<dimword 64 ->w2n scratch+40<=w2n a ->(w2n a<w2n si+first \/ w2n si+96<=w2n a) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma input_tail_return first ctx e:input_tail_frame first ctx(panLang.Return e).
Proof. intros F start s t si a scratch ret M R L Fit Low Sep E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _ <-;reflexivity. Qed.
Lemma input_layout_bind {F}(s:state 64 F) si a scratch ctx k v sh:k<>strlit "si" ->shape_of v=sh ->
input_word_layout s si a scratch ctx ->input_word_layout(set_var k v s) si a scratch ((k,sh)::ctx).
Proof. intros Ne Sh (Si & T & Sc & Floor);split;[apply bind_other;assumption|];split;[exact(extend_local_shapes s ctx k v sh T Sh)|auto]. Qed.
Lemma input_tail_decl first ctx k sh e q:k<>strlit "si" ->input_tail_frame first ((k,sh)::ctx)q ->input_tail_frame first ctx(Dec k sh e q).
Proof.
intros Ne Rest F start s t si a scratch ret M R L Fit Low Sep E.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ R E) as(v & last & V & Sh & At & Body).
destruct(returned_decl _ _ _ _ _ _ _ E) as(v2 & last2 & V2 & Body2 & ->).
rewrite V in V2;injection V2 as <-;rewrite Body in Body2;injection Body2 as <-.
exact(Rest F start (set_var k v s) last si a scratch ret M At (input_layout_bind s si a scratch ctx k v sh Ne Sh L) Fit Low Sep Body).
Qed.
Lemma input_layout_equal {F}(s u:state 64 F) si a scratch ctx:locals u=locals s ->globals u=globals s ->
input_word_layout s si a scratch ctx ->input_word_layout u si a scratch ctx.
Proof. intros L G;unfold input_word_layout,has_word,local_shapes;rewrite L,G;auto. Qed.
Lemma input_tail_store first ctx off e q:first<=off<96 ->scalar_source ctx e ->input_tail_frame first ctx q ->
input_tail_frame first ctx(Seq(panLang.Store(increment(strlit "si")(n2w off))e)q).
Proof.
intros Off Scalar Rest F start s t si a scratch ret M R L Fit Low Sep E;destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Body).
destruct(store_keeps_bindings _ _ _ _ Put) as(Locs & Globs).
assert(At:reached Qz15.entry_call start q u) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Put)]).
rewrite(Rest F start u t si a scratch ret M At (input_layout_equal s u si a scratch ctx Locs Globs L) Fit Low Sep Body).
destruct(stored_value _ _ _ _ Put) as(v & V);destruct(Scalar F s v (proj1(proj2 L)) V) as(x & ->).
apply(store_scalar_other s u _ _ _ x (increment_eval _ _ _ _ (proj1 L)) V Put);intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
End Qz61c.

Module Qz61d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz603 Qz1ba Qzd6.
Import Qz606 Qz602 Qz601.
Import Qz616 Qz617 Qz614 Qz608 Qz343 Qzc7.
Import Qz618 Qz619 Qz61a Qz61b.
Import Qz61c.
Definition callee_retains_input f args:=forall F(start s:state 64 F) vs pc ls rt (z:state 64 F) val a scratch,
mapped start ->mapped s ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
reached Qz15.entry_call start pc(set_locals ls(dec_clock s)) ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->allocated_through(w2n a+8)(globals s) ->
w2n scratch+40<=w2n a ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->memory z a=memory s a.
Lemma tail_binding_view {F} k sh f args q root (start s t:state 64 F) ret:
reached root start (DecCall k sh f args q) s ->evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh /\reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\t=leave_local s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E];destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|]z] eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r last] eqn:Tail;injection E as -> <-.
assert(Entry:Qz1d0.entry_call s f args b ls rt) by(exists vs;auto).
exists vs,b,ls,rt,v,z,last;split;[reflexivity|];split;[exact L|];split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[congruence|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|];auto.
Qed.
Lemma input_tail_bind first ctx k sh f args q:k<>strlit "si" ->decoder_heap_table f=true ->
preserves_key(strlit "ssz_offs") 6 f=true ->callee_retains_input f args ->
input_tail_frame first ((k,sh)::ctx)q ->input_tail_frame first ctx(DecCall k sh f args q).
Proof.
intros Diff KeepsHeap KeepsScratch Preserve Rest F start s t si a scratch ret M R L Fit Low Sep E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Shape & At & Body & ->).
pose proof(path_mapped _ _ _ _ M R) as Ms;destruct L as(Si & Types & Sc & Floor).
pose proof(Preserve F start s vs pc ls rt z val a scratch M Ms Args Look Visit Sc Floor Low Call) as W.
rewrite(proj1 Ms) in Look.
pose proof(decoder_heap_sound (w2n a+8) f KeepsHeap vs pc ls rt Look (dec_clock s) z val Ms Floor Call) as Fz.
pose proof(preserves_key_sound (strlit "ssz_offs") 6 f KeepsScratch vs pc ls rt Look (set_locals ls(dec_clock s)) z _ (proj1 Ms) Call) as Sz.
assert(Base:input_word_layout(set_locals(locals s)z) si a scratch ctx) by(exact(conj Si(conj Types(conj (eq_trans Sz Sc) Fz)))).
lazymatch type of Body with evaluate(_,?st)=_=>exact(eq_trans(Rest F start st last si a scratch ret M At (input_layout_bind _ _ _ _ _ _ _ _ Diff Shape Base) Fit Low Sep Body) W) end.
Qed.
End Qz61d.

Module Qz61e.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz8a Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition strictly_before_array {F}(s t:state 64 F)(arr:word 64):=forall a,w2n a<w2n arr ->memory t a=memory s a.
Lemma positive_length_frame {F}(s t:state 64 F) k e arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s k(n2w j) ->
8<=w2n arr<=w2n heap_limit ->0<j<1073741824 ->evaluate(panLang.Store(prior_length_address k)e,s)=(None,t) ->strictly_before_array s t arr.
Proof.
intros M A I Range J Run;pose proof(prior_length_eval s k arr j A I) as Addr.
assert(P:w2n(arr-n2w 8)%w=w2n arr-8) by(rewrite word_sub_w2n by(apply WORD_LS;exact(proj1 Range));reflexivity).
intros a Low;apply(store_above s t (prior_length_address k) e _ (w2n arr) M Addr);[rewrite frame_slot_offset by(change(w2n heap_limit) with 2952790016 in Range;change(dimword 64) with 18446744073709551616;lia);lia|exact Run|exact Low].
Qed.
Lemma guarded_length_frame {F}(s t:state 64 F) arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->
8<=w2n arr<=w2n heap_limit ->j<1073741824 ->evaluate(if_previous,s)=(None,t) ->strictly_before_array s t arr.
Proof.
intros M A I Fit J E;unfold if_previous in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(N.eq_dec j 0) as[->|Pos].
- assert(Z:eval s(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 0))) by(cbn [eval loc];rewrite I;reflexivity).
rewrite Z in E;change(evaluate(panLang.Skip,s)=(None,t)) in E;rewrite evaluate_eqn in E;injection E as <-;intros a _;reflexivity.
- destruct(eval s(Cmp Less(panLang.Const(n2w 0))(loc "i"))) as[[[w]| | ]|] in E;try discriminate E.
destruct(negb _) in E;[exact(positive_length_frame s t _ _ arr j M A I Fit ltac:(lia) E)|rewrite evaluate_eqn in E;injection E as <-;intros a _;reflexivity].
Qed.
Lemma written_pointer_frame {F}(s t:state 64 F) e arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->
w2n arr<=w2n heap_limit ->j<1073741824 ->evaluate(panLang.Store(indexed_address(strlit "arr")(strlit "i")16)e,s)=(None,t) ->strictly_before_array s t arr.
Proof.
intros M A I Fit J Run;intros a Low;apply(store_above s t (indexed_address(strlit "arr")(strlit "i")16) e _ (w2n arr) M (indexed_eval _ _ _ _ _ _ A I));[unfold indexed_word;rewrite word_mul_n2w,frame_slot_offset by(change(w2n heap_limit) with 2952790016 in Fit;change(dimword 64) with 18446744073709551616;lia);lia|exact Run|exact Low].
Qed.
Theorem strict_split_row {F}(s t:state 64 F) arr j:mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->
8<=w2n arr<=w2n heap_limit ->j<1073741824 ->evaluate(split_row,s)=(None,t) ->
strictly_before_array s t arr /\has_word t(strlit "i")(n2w(j+1)).
Proof.
intros M A I Fit J Run;pose proof Run as Orig;rewrite split_row_shape in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as(o & last & Ov & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
destruct(seq_done _ _ _ _ Body) as(u & Check & Rest);destruct(seq_done _ _ _ _ Rest) as(v & Maybe & R);destruct(seq_done _ _ _ _ R) as(z & Put & Bumps).
assert(Me:mapped en) by exact M.
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) split_guard eq_refl en u _ (proj1 Me) Check) as Data.
assert(Ae:has_word en(strlit "arr")arr) by(apply bind_other;[discriminate|exact A]);assert(Ie:has_word en(strlit "i")(n2w j)) by(apply bind_other;[discriminate|exact I]).
assert(Au:has_word u(strlit "arr")arr) by(unfold has_word;rewrite(Qz8e.framed_sound _ split_guard eq_refl _ _ _ Check Logic.I);exact Ae).
assert(Iu:has_word u(strlit "i")(n2w j)) by(unfold has_word;rewrite(Qz8e.framed_sound _ split_guard eq_refl _ _ _ Check Logic.I);exact Ie).
assert(Av:has_word v(strlit "arr")arr) by(unfold has_word;rewrite(Qz8e.framed_sound _ if_previous eq_refl _ _ _ Maybe Logic.I);exact Au).
assert(Iv:has_word v(strlit "i")(n2w j)) by(unfold has_word;rewrite(Qz8e.framed_sound _ if_previous eq_refl _ _ _ Maybe Logic.I);exact Iu).
pose proof(mapped_preserved _ _ _ _ Check Me) as Mu;pose proof(guarded_length_frame u v arr j Mu Au Iu Fit J Maybe) as P.
pose proof(written_pointer_frame v z _ arr j (mapped_preserved _ _ _ _ Maybe Mu) Av Iv (proj2 Fit) J Put) as W.
destruct(seq_done _ _ _ _ Bumps) as(y & Prev & Next);destruct(assignment_state _ _ _ _ Prev) as(pv & Pv & ->);destruct(assignment_state _ _ _ _ Next) as(iv & Iv0 & ->).
split.
- intros a Low;change(memory z a=memory s a);rewrite W,P by exact Low;pose proof(f_equal fst Data) as D;change(memory u=memory s) in D;rewrite D;reflexivity.
- pose proof(nested_stride_sound (strlit "i") split_row 1 eq_refl s _ I) as N;rewrite Orig in N;rewrite word_add_n2w in N;exact N.
Qed.
Theorem strict_split_loop {F} arr n:forall j(s t:state 64 F),mapped s ->has_word s(strlit "arr")arr ->
has_word s(strlit "i")(n2w j) ->has_word s(strlit "count")(n2w n) ->8<=w2n arr<=w2n heap_limit ->
j<=n ->n<1073741824 ->evaluate(While split_loop_test split_row,s)=(None,t) ->strictly_before_array s t arr.
Proof.
intros j s;remember(clock s) as fuel;revert j s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros j s -> t M A I C Fit J N Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(split_guard_value s j n I C J N) in Run.
destruct(N.ltb_spec j n) as[Lt|Done] in Run.
2:{ cbn in Run;injection Run as <-;intros a _;reflexivity. }
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(byte_flow_sound split_row eq_refl _ _ _ Row) as Flow;destruct r;try discriminate;contradiction. }
destruct(strict_split_row (dec_clock s) u arr j M A I Fit ltac:(lia) Row) as(W & Id).
assert(Au:has_word u(strlit "arr")arr) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "arr") split_row eq_refl _ _ _ Row Logic.I);exact A).
assert(Cu:has_word u(strlit "count")(n2w n)) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "count") split_row eq_refl _ _ _ Row Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
pose proof(IH(clock u) ltac:(lia) (j+1) u eq_refl t (mapped_preserved _ _ _ _ Row M) Au Id Cu Fit ltac:(lia) N Run) as Rest.
intros a L;exact(eq_trans(Rest a L)(W a L)).
Qed.
End Qz61e.

Module Qz61f.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition first_offset_test:=match split_first_tail with Seq(If g _ _) _=>g|_=>panLang.Const(n2w 0) end.
Lemma first_offset_nonzero_count {F}(s:state 64 F) first:has_word s(strlit "first")first ->
eval s first_offset_test=Some(ValWord(n2w 0)) ->0<w2n(word_lsr first 2).
Proof.
intros V G;rewrite w2n_lsr;change(0<w2n first/4).
destruct(N.lt_ge_cases (w2n first) 4) as[Small|Enough];[|lia].
assert(Cases:first=n2w 0 \/ first=n2w 1 \/ first=n2w 2 \/ first=n2w 3).
{ rewrite <-(n2w_w2n first) at 1 2 3 4;assert(w2n first=0 \/w2n first=1 \/w2n first=2 \/w2n first=3) by lia;intuition congruence. }
change(eval s(Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Equal(loc "first")(panLang.Const(n2w 0));
Cmp NotEqual(Op And[loc "first";panLang.Const(n2w 3)])(panLang.Const(n2w 0));Cmp Lower(loc "len")(loc "first")]))=Some(ValWord(n2w 0))) in G.
cbn [eval loc extra.OPT_MMAP] in G;rewrite V in G;destruct Cases as[->|[->|[->| ->]]];
destruct(FLOOKUP(locals s)(strlit "len")) as[[[len]| | ]|] in G;cbn [ValWord word_cmp] in G;
try lazymatch type of G with context[(?a <+ ?b)%w]=>destruct(a <+ b)%w in G end;discriminate G.
Qed.
Theorem positive_allocated_count {F}(start last:state 64 F):code start=guest_table ->
reached Qz15.entry_call start split_array_site last ->
exists count,has_word last(strlit "count")count /\0<w2n count<1073741824.
Proof.
intros C At;destruct(recover_route _ _ _ _ _ _ installed_split_route C At) as(s & Site & q1 & u & [= <-] & D1 & q2 & v & [= <-] & Guard & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Lim & _ & ->).
inversion D1;subst;inversion Guard;subst;inversion D2;subst;inversion Lim;subst.
lazymatch goal with V:eval s _=Some ?v|-_=>destruct(installed_split_first F s v V) as(first & -> & Small) end.
assert(Positive:0<w2n(word_lsr first 2)).
{ set(st:=set_var(strlit "first")(ValWord first)s).
apply(first_offset_nonzero_count st first (bind_same _ _ _)).
assert(Cs:code st=guest_table) by(exact(eq_trans(reached_code _ _ _ _ Site) C)).
lazymatch goal with G:evaluate(_,set_var _ (ValWord first)s)=(None,?u)|-_=>exact(proj1(passed_ssz_guard_state st u first_offset_test (n2w 21) Cs G)) end. }
lazymatch goal with V:eval ?st(panLang.Shift _ _ _)=Some ?v|-_=>
assert(I:has_word st(strlit "first")first) by(unfold has_word;lazymatch goal with G:evaluate(?guard,?u)=(None,st)|-_=>rewrite(Qz8e.framed_sound (strlit "first") guard eq_refl u st _ G Logic.I);apply bind_same end);
cbn [eval] in V;rewrite I in V;injection V as <- end.
exists(word_lsr first 2);split.
- unfold has_word;lazymatch goal with E:evaluate(?guard,_)=(None,?st)|-FLOOKUP(locals ?st)_=_=>rewrite(Qz8e.framed_sound (strlit "count") guard eq_refl _ _ _ E Logic.I);apply bind_same end.
- split;[exact Positive|rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296) in Small;lia].
Qed.
End Qz61f.

Module Qz620.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz61e Qz61f Qz600 Qz601 Qz61a Qz99 Qzc7 Qzb0 Qz602 Qz2ef Qz9b Qz1a0 Qz1e0 Qz24e Qz2e3 Qz311 Qza1 Qz1f0 Qz505 Qz603.
Lemma strict_after_reserve {F}(s t:state 64 F) ret arr n:mapped s ->
has_word s(strlit "arr")arr ->has_word s(strlit "count")(n2w n) ->8<=w2n arr<=w2n heap_limit ->0<n<1073741824 ->
evaluate(split_after_reserve,s)=(Some(panSem.Return ret),t) ->strictly_before_array s t arr.
Proof.
intros M A C Fit N Run;rewrite split_after_reserve_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(i & u & [= <-] & U & ->).
destruct(returned_decl _ _ _ _ _ _ _ U) as(prev & v & P & V & ->).
lazymatch type of V with evaluate(_,?st)=_=>set(en:=st) in V end.
assert(Ae:has_word en(strlit "arr")arr) by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact A]]).
assert(Ce:has_word en(strlit "count")(n2w n)) by(apply bind_other;[discriminate|apply bind_other;[discriminate|exact C]]).
assert(I:has_word en(strlit "i")(n2w 0)) by(apply bind_other;[discriminate|apply bind_same]).
destruct(Qzc7.seq_return_after (While split_loop_test split_row) _ _ _ _ (fun st fin r E=>byte_flow_sound (While split_loop_test split_row) eq_refl st fin (Some(panSem.Return r)) E) V) as(z & Loop & Finish).
pose proof(strict_split_loop arr n 0 en z M Ae I Ce Fit (N.le_0_l _) (proj2 N) Loop) as Keep.
assert(Az:has_word z(strlit "arr")arr) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "arr") (While split_loop_test split_row) eq_refl _ _ _ Loop Logic.I);exact Ae).
assert(Cz:has_word z(strlit "count")(n2w n)) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "count") (While split_loop_test split_row) eq_refl _ _ _ Loop Logic.I);exact Ce).
destruct(return_after_store _ _ _ _ _ _ Finish) as(last & Put & End).
pose proof(positive_length_frame z last _ _ arr n (mapped_preserved _ _ _ _ Loop M) Az Cz Fit N Put) as W.
unfold split_result in End;rewrite evaluate_eqn in End;cbn [evaluate_body] in End;destruct(eval last _) in End;try discriminate End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End];intros a L;change(memory last a=memory s a);exact(eq_trans(W a L)(Keep a L)).
Qed.
Theorem strict_split_allocation {F}(s t:state 64 F) ret arr n:mapped s ->heap_ptr_at s arr ->8<=w2n arr<=w2n heap_limit ->
has_word s(strlit "count")(n2w n) ->0<n<1073741824 ->evaluate(split_array_site,s)=(Some(panSem.Return ret),t) ->
strictly_before_array s t arr.
Proof.
intros M H Fit Count N Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & u & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st u _ val (proj1 M) eq_refl Call) as(h & Hp & _ & _ & -> & Mem & _) end.
change(heap_ptr_at s h) in Hp;unfold heap_ptr_at in Hp,H;rewrite H in Hp;injection Hp as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st) in Tail end.
assert(Ce:has_word en(strlit "count")(n2w n)) by(apply bind_other;[discriminate|exact Count]).
pose proof(strict_after_reserve en last ret arr n (mapped_preserved _ _ _ _ Call M) (bind_same _ _ _) Ce Fit N Tail) as W.
intros a L;change(memory last a=memory s a);rewrite W by exact L;exact(f_equal(fun mem=>mem a)Mem).
Qed.
Theorem installed_strict_split {F}(start s t:state 64 F) ret arr:mapped start ->mapped s ->reached Qz15.entry_call start split_ssz_body s ->
heap_ptr_at s arr ->8<=w2n arr<=w2n heap_limit ->evaluate(split_ssz_body,s)=(Some(panSem.Return ret),t) ->strictly_before_array s t arr.
Proof.
intros Ms M Site H Fit Run;pose proof(proj1 Ms) as Cs;change(evaluate(Seq split_first_guard split_nonempty,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_first_guard,s)) as[r u] eqn:G in Run.
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) split_first_guard eq_refl s u r (proj1 M) G) as MG.
destruct r as[r|] in G,MG,Run.
{ injection Run as _ <-;intros a _;exact(f_equal(fun obs=>fst obs a)MG). }
assert(Su:reached Qz15.entry_call start split_nonempty u) by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ G)]).
destruct(checked_prefix_path _ _ _ _ split_reserve_path _ _ _ _ _ Su Run) as(b & last & P & At & _ & Body).
destruct(before_mark_state _ _ _ _ _ P) as(pre & Cut & Before).
pose proof(mapped_preserved _ _ _ _ G M) as Mu.
pose proof(arithmetic_read_only_sound _ (arithmetic_functions_sound 3) (before_mark split_array_mark split_nonempty) eq_refl u pre _ (proj1 Mu) Cut) as Clean.
assert(B:memory_globals b=memory_globals s) by(exact(eq_trans(eq_sym Before)(eq_trans Clean MG))).
assert(Hb:heap_ptr_at b arr) by(unfold heap_ptr_at;rewrite(f_equal snd B:globals b=globals s);exact H).
destruct(positive_allocated_count start b Cs At) as(cnt & Count & Limit).
rewrite <-(n2w_w2n cnt) in Count.
assert(Mb:mapped b) by exact(path_mapped _ _ _ _ Ms At).
pose proof(strict_split_allocation b last ret arr (w2n cnt) Mb Hb Fit Count Limit Body) as W.
destruct(caller_path_exit_memory _ _ _ _ _ P _ _ Body) as(z & R & Out);rewrite Run in R;injection R as <-.
intros a L;rewrite(f_equal fst Out:memory t=memory last),W by exact L;exact(f_equal(fun obs=>fst obs a)B).
Qed.
Theorem installed_strict_bytes_list {F}(start s t:state 64 F) ret arr:mapped start ->
reached Qz15.entry_call start (function_body guestFn_decode_bytes_list) s ->
heap_ptr_at s arr ->8<=w2n arr<=w2n heap_limit ->
evaluate(function_body guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->strictly_before_array s t arr.
Proof.
intros M R Hp Fit E;pose proof(path_mapped _ _ _ _ M R) as Ms.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Cont & Tail).
assert(Fn:FLOOKUP guest_table(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(split_ssz_body,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite(proj1 Ms) in Look;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as Eq;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(installed_strict_split start entry z val arr M Ms Visit Hp Fit Call) as Keep end.
lazymatch type of Tail with evaluate(_,?bound)=_=>pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) bytes_list_tail eq_refl bound last _ (proj1(path_mapped _ _ _ _ M Cont)) Tail) as Clean end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs2 & pc2 & ls2 & rt2 & v2 & z2 & last2 & Args2 & Look2 & Call2 & Tail2 & ->).
rewrite Args in Args2;injection Args2 as <-;rewrite(proj1 Ms),Look in Look2;injection Look2 as <- <- <-.
rewrite Call in Call2;injection Call2 as <- <-;rewrite Tail in Tail2;injection Tail2 as <-.
intros a Earlier;change(memory last a=memory s a);rewrite(f_equal fst Clean:memory last=memory z);apply Keep,Earlier.
Qed.
End Qz620.

Module Qz621.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz603 Qz1ba Qzd6.
Import Qz606 Qz602 Qz601.
Import Qz616 Qz617 Qz614 Qz608 Qz343 Qzc7.
Import Qz618 Qz619 Qz61a Qz61b.
Import Qz61c.
Import Qz61d.
Import Qz620.
Lemma requests_keep_input args:callee_retains_input(strlit "decode_requests")args.
Proof.
intros F start s vs pc ls rt z val a scratch M Ms A Look R Sc (hp & H & Earlier & Fit) Low E.
assert(Fn:FLOOKUP guest_table(strlit "decode_requests")=Some([(strlit "p",One);(strlit "len",One)],(request_data,One))) by(vm_compute;reflexivity).
rewrite(proj1 Ms) in Look;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
exact(request_decoder_frame (set_locals ls(dec_clock s)) z scratch hp a val Ms H Sc Low ltac:(lia) Fit E).
Qed.
Lemma witness_lists_keep_input args:callee_retains_input(strlit "decode_bytes_list")args.
Proof.
intros F start s vs pc ls rt z val a scratch M Ms A Look R Sc (hp & H & Earlier & Fit) Low E.
assert(Fn:FLOOKUP guest_table(strlit "decode_bytes_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)],(function_body guestFn_decode_bytes_list,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite(proj1 Ms) in Look;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
exact(installed_strict_bytes_list start (set_locals ls(dec_clock s)) z val hp M R H ltac:(lia) E a ltac:(lia)).
Qed.
Lemma fixed_counts_keep_input e sz lim:sz<>n2w 0 ->callee_retains_input(strlit "ssz_fixed_list_count")[e;panLang.Const sz;panLang.Const lim].
Proof.
intros NZ F start s vs pc ls rt z val a scratch M Ms A Look R Sc Floor Low E.
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
cbn [extra.OPT_MMAP] in A;destruct(eval s e) as[v|] eqn:V in A;[injection A as <-|discriminate A].
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of E with evaluate(_,?st)=_=>exact(f_equal(fun obs=>fst obs a)(fixed_count_data st z val sz (proj1 Ms) eq_refl NZ E)) end.
Qed.
End Qz621.

Module Qz622.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz603 Qz1ba Qzd6.
Import Qz606 Qz602 Qz601.
Import Qz616 Qz617 Qz614 Qz608.
Import Qz618 Qz619 Qz61a Qz61b.
Import Qz61c.
Import Qz343 Qzc7.
Lemma input_tail_reader first ctx p q:(forall k,Qz8e.framed k p=true) ->
arithmetic_read_only(arithmetic_reader 5)p=true ->Qz171.falls_through p=true ->
input_tail_frame first ctx q ->input_tail_frame first ctx(Seq p q).
Proof.
intros Frame Safe Fall Rest F start s t si a scratch ret M R (Si & Types & Sc & Floor) Fit Low Sep E.
destruct(returning_sequence p q s t ret Fall E) as(u & Read & Body).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) p Safe s u _ (proj1(path_mapped _ _ _ _ M R)) Read) as Data.
assert(At:reached Qz15.entry_call start q u) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Read)]).
assert(K:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k) by(intro k;exact(Qz8e.framed_sound k p(Frame k)_ _ _ Read Logic.I)).
assert(L:input_word_layout u si a scratch ctx).
{ split;[unfold has_word;rewrite K;exact Si|];split;[intros k sh A v;rewrite K;exact(Types k sh A v)|];rewrite(f_equal snd Data:globals u=globals s);auto. }
rewrite(Rest F start u t si a scratch ret M At L Fit Low Sep Body);exact(f_equal(fun obs=>fst obs a)Data).
Qed.
Definition witness_scan args:=While(Cmp Less(loc "i")(panLang.Const(n2w 3)))(scratch_row args).
Lemma input_tail_scan first ctx args q:ALOOKUP ctx(strlit "i")=None ->input_tail_frame first ctx q ->
input_tail_frame first ctx(Dec(strlit "i") One(panLang.Const(n2w 0))(Seq(witness_scan args)q)).
Proof.
intros Fresh Rest F start s t si a scratch ret M R (Si & Types & Sc & Floor) Fit Low Sep E.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ R E) as(v & last & Init & _ & Rb & Run);injection Init as <-.
set(b:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
assert(No:@return_spec F (fun _=>False)(witness_scan args)) by(apply while_return_spec;intros x y w Bad;exact(ordinary_or_raise_sound (scratch_row args) eq_refl _ _ _ Bad)).
destruct(seq_return_after (witness_scan args) q b last ret No Run) as(u & Loop & Body).
assert(Ru:reached Qz15.entry_call start q u) by(eapply reached_child;[exact Rb|exact(seq_right_run _ _ _ _ Loop)]).
destruct(scratch_scan_frame args 3 scratch a 0 b u Sc ltac:(apply bind_same) ltac:(lia) ltac:(lia) ltac:(lia) Loop) as(W & G).
assert(K:forall k,k<>strlit "i" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k Ne;assert(Frame:Qz8e.framed k(witness_scan args)=true) by(change(negb(bool_decide(k=strlit "i"))=true);rewrite bool_decide_eq_false_2 by exact Ne;reflexivity).
rewrite(Qz8e.framed_sound k _ Frame _ _ _ Loop Logic.I);unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(L:input_word_layout u si a scratch ctx).
{ split;[unfold has_word;rewrite K by discriminate;exact Si|];split.
- intros k sh A v;rewrite K by(intro Eq;subst k;congruence);exact(Types k sh A v).
- rewrite G;auto. }
pose proof(Rest F start u last si a scratch ret M Ru L Fit Low Sep Body) as End.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v2 & final & Init & Run2 & ->);injection Init as <-;unfold b in Run;rewrite Run in Run2;injection Run2 as <-;exact(eq_trans End W).
Qed.
End Qz622.

Module Qz623.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz603 Qz1ba Qzd6.
Import Qz606 Qz602 Qz601.
Import Qz616 Qz617 Qz614 Qz608 Qz343 Qzc7.
Import Qz618 Qz619 Qz61a Qz61b.
Import Qz61c.
Import Qz61d.
Import Qz621 Qz622 Qz60d.
Ltac verify_input_tail := repeat first[
apply input_tail_store;[lia|first[apply scalar_operation|apply scalar_slot;reflexivity|apply scalar_pair_field;[lia|reflexivity]]|]|
apply input_tail_bind;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity|first[apply requests_keep_input|apply witness_lists_keep_input|apply fixed_counts_keep_input;discriminate]|]|
apply input_tail_scan;[reflexivity|]|
apply input_tail_decl;[discriminate|]|
apply input_tail_reader;[intro;reflexivity|vm_compute;reflexivity|reflexivity|]|
apply input_tail_return].
Theorem input_fields_frame:input_tail_frame 8 [] input_fields.
Proof. verify_input_tail. Qed.
Definition input_witness_fields:=match Qz1d4.find_binding(strlit "rq") input_fields with
|Some(DecCall _ _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.
Theorem witness_fields_frame:input_tail_frame 40 [] input_witness_fields.
Proof. verify_input_tail. Qed.
End Qz623.

Module Qz624.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz619.
Theorem decoder_allocation_floor {F}(s t:state 64 F) name sh body bytes hp ret:
arena_check decoder_heap_table body=true ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(DecCall name sh (strlit "alloc")[panLang.Const bytes]body,s)=(Some(panSem.Return ret),t) ->
allocated_through(w2n hp+w2n bytes)(globals t).
Proof.
intros Safe M Hp Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & u & Args & Look & Alloc & Run & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z bytes v (proj1 M) eq_refl Alloc) as(p & H & Room & Cap & -> & _ & G);pose proof(mapped_preserved _ _ _ _ Alloc (M:mapped en)) as Mz end.
change(heap_ptr_at s p) in H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(Floor:allocated_through(w2n hp+w2n bytes)(globals z)) by(exists(heap_next hp bytes);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|split;auto]).
lazymatch type of Run with evaluate(_,?en)=_=>exact(credit_check_sound _ (unrelated_heap_floor _) _ (decoder_heap_sound _) body Safe en u _ Mz Floor Run Logic.I) end.
Qed.
Definition payload_fields_body:=match function_body guestFn_decode_payload with Seq _ (DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem payload_return_floor {F}(s t:state 64 F) pl ret:mapped s ->heap_ptr_at s pl ->w2n pl<=w2n heap_limit ->
evaluate(function_body guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->allocated_through(w2n pl+136)(globals t).
Proof.
intros M H Fit E;destruct(returning_sequence payload_length_gate (DecCall(strlit "pl") One(strlit "alloc")[panLang.Const(n2w 136)]payload_fields_body) s t ret eq_refl E) as(a & Gate & Run).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) payload_length_gate eq_refl s a _ (proj1 M) Gate) as Clean.
exact(decoder_allocation_floor a t _ _ payload_fields_body (n2w 136) pl ret eq_refl (mapped_preserved _ _ _ _ Gate M) ltac:(unfold heap_ptr_at;rewrite(f_equal snd Clean:globals a=globals s);exact H) Fit Run).
Qed.
End Qz624.

Module Qz625.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60d Qz623 Qz61d Qz61c Qz624.
Lemma input_fields_return_value {F}(start s t:state 64 F) si ret:reached Qz15.entry_call start input_fields s ->
has_word s(strlit "si")si ->evaluate(input_fields,s)=(Some(panSem.Return ret),t) ->ret=ValWord si.
Proof.
intros R Si E;assert(Site:prefix_target return_mark [strlit "si"] input_fields=Some(panLang.Return(loc "si"))) by reflexivity.
destruct(checked_prefix _ _ _ _ Site _ _ _ _ _ R E) as(b & last & At & Slots & Run).
apply returned_expression in Run;change(FLOOKUP(locals b)(strlit "si")=Some ret) in Run;rewrite(Slots _ (or_introl eq_refl)),Si in Run;congruence.
Qed.
Theorem returned_input_binding {F}(start s t:state 64 F) si pl scratch raw n ret:
mapped start ->reached Qz15.entry_call start input_payload_binding s ->
has_word s(strlit "si")si ->heap_ptr_at s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->
extra.OPT_MMAP(eval s)payload_args=Some[ValWord raw;ValWord n] ->evaluate(input_payload_binding,s)=(Some(panSem.Return ret),t) ->
ret=ValWord si /\memory t si=panSem.Word pl /\memory t pl=panSem.Word raw /\
(forall bound:word 64,w2n raw+w2n n<=w2n bound ->w2n(raw+n2w 32)%w+27<=w2n bound).
Proof.
intros M Site Si Hp Sc Gap Order Fit A E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Shape & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_payload,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(entry:=x) in * end.
assert(P:has_word entry(strlit "p")raw) by reflexivity.
assert(L:has_word entry(strlit "len")n) by reflexivity.
destruct(returned_payload_pointer start entry z raw pl scratch val M Visit P Hp Sc ltac:(lia) Fit Call) as(-> & Raw).
destruct(return_after_store _ _ _ _ _ _ Body) as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(install:=b) in * end.
assert(SiB:has_word install(strlit "si")si) by(apply bind_other;[discriminate|exact Si]).
assert(PlB:has_word install(strlit "pl")pl) by apply bind_same.
pose proof(increment_eval install(strlit "si")si(n2w 0) SiB) as Dest;rewrite(proj1 WORD_ADD_0) in Dest.
destruct(stored_word install u _ (loc "pl") si pl Dest PlB Put) as(_ & W & Rest).

assert(At:reached Qz15.entry_call start input_fields u) by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
destruct(store_keeps_bindings _ _ _ _ Put) as(Locs & G).
assert(Siu:has_word u(strlit "si")si) by(unfold has_word;rewrite Locs;exact SiB).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(full_globals_sound (strlit "ssz_offs") _ (preserves_key_sound (strlit "ssz_offs") 6) (function_body guestFn_decode_payload) eq_refl entry z _ (proj1 Ms) Call);exact Sc. }
destruct(payload_return_floor entry z pl (ValWord pl) Ms Hp Fit Call) as(hp & Hz & Room & Cap).
assert(Hu:heap_ptr_at u hp) by(unfold heap_ptr_at;rewrite G;exact Hz).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G;exact Sz).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/ w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Low Earlier Where;apply(input_fields_frame F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Low|destruct Where as[->|];[left;lia|right;assumption]|exact Tail].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
split;[exact(input_fields_return_value start u last si ret At Siu Tail)|].
split;[change(memory last si=panSem.Word pl);rewrite(Keep si Gap ltac:(lia) (or_introl eq_refl));exact W|];split.
- change(memory last pl=panSem.Word raw);rewrite(Keep pl ltac:(lia) ltac:(lia) (or_intror Order)),Rest by(intro Eq;apply(f_equal w2n) in Eq;lia);exact Raw.
- intros bound Room0;exact(decoded_beneficiary_range entry z _ raw n bound (proj1 Ms) L Call Room0).
Qed.
End Qz625.

Module Qz626.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f Qz625.
Definition returned_input_cells {F}(t:state 64 F) ret si pl raw:=ret=ValWord si /\memory t si=panSem.Word pl /\memory t pl=panSem.Word raw.
Lemma cells_at_same_memory {F}(s t:state 64 F) ret si pl raw:memory t=memory s ->returned_input_cells s ret si pl raw ->returned_input_cells t ret si pl raw.
Proof. unfold returned_input_cells;intros ->;auto. Qed.
Lemma declared_return_view {F} k sh e q root (start s t:state 64 F) ret:
reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->
exists v u,eval s e=Some v /\reached root start q(set_var k v s) /\evaluate(q,set_var k v s)=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intros At Run;destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run) as(v & u & Ev & Sh & R & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v2 & u2 & Ev2 & Tail2 & ->);rewrite Ev in Ev2;injection Ev2 as <-;rewrite Tail in Tail2;injection Tail2 as <-;exists v,u;auto.
Qed.
Theorem returned_request_slice {F}(start s t:state 64 F) scratch lo hi rq n base (limit si pl:word 64) ret:
mapped start ->reached Qz15.entry_call start payload_offsets_site s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s pl ->
has_word s(strlit "si")si ->has_word s(strlit "np")base ->has_word s(strlit "o_pl")lo ->
has_word s(strlit "o_vh")hi ->has_word s(strlit "o_rq")rq ->has_word s(strlit "nlen")n ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n base+w2n n<=w2n limit ->
evaluate(payload_offsets_site,s)=(Some(panSem.Return ret),t) ->
returned_input_cells t ret si pl (base+n2w 44)%w /\w2n((base+n2w 44)+n2w 32)%w+27<=w2n limit.
Proof.
intros M Site Sc Hp Si Np Lo Hi Rq Len Gap Order Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M Site)) as C.
destruct(checked_prefix_path _ _ _ _ payload_after_offset_check _ _ _ _ _ Site E) as(b & last & Path & At & Slots & Run).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
destruct(checked_request_payload s pre scratch lo hi rq n base limit C Sc Lo Hi Rq Len ltac:(pose proof(w2n_lt pl);lia) Room Cut) as(-> & Bound).
assert(Keys:forall k,List.In k request_keys ->forall w,has_word s k w ->has_word b k w) by(intros k InK w Word;unfold has_word;rewrite(Slots k InK);exact Word).
assert(Globals:forall key,call_global_check key(preserves_key key 5) request_offset_prefix=true ->FLOOKUP(globals b)key=FLOOKUP(globals s)key).
{ intros key Check;rewrite <-(f_equal snd Data:globals pre=globals b);exact(full_globals_sound _ _ (preserves_key_sound _ 5) _ Check s pre None C Cut). }
assert(Args:extra.OPT_MMAP(eval b)payload_args=Some[ValWord(base+n2w 44)%w;ValWord(hi-n2w 44)%w]).
{ cbn [payload_args extra.OPT_MMAP loc eval].
rewrite(Keys (strlit "np") ltac:(cbn;auto) _ Np),(Keys (strlit "o_pl") ltac:(cbn;auto) _ Lo),(Keys (strlit "o_vh") ltac:(cbn;auto) _ Hi).
change(Some[ValWord(base+(n2w 44+n2w 0))%w;ValWord(hi-n2w 44)%w]=Some[ValWord(base+n2w 44)%w;ValWord(hi-n2w 44)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(returned_input_binding start b last si pl scratch (base+n2w 44)%w (hi-n2w 44)%w ret M At (Keys (strlit "si") ltac:(cbn;auto) _ Si) ltac:(unfold heap_ptr_at;rewrite Globals by reflexivity;exact Hp) ltac:(rewrite Globals by reflexivity;exact Sc) Gap Order Fit Args Run) as(Out & Obj & Raw & Range).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Run) as(z & Run2 & Data2);rewrite E in Run2;injection Run2 as <-.
split;[apply(cells_at_same_memory last t _ _ _ _ (f_equal fst Data2));exact(conj Out(conj Obj Raw))|exact(Range limit Bound)].
Qed.
End Qz626.

Module Qz627.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz626 Qz610 Qz611.
Theorem returned_request_header {F}(start s t:state 64 F) scratch n base (limit si pl:word 64) ret:
mapped start ->reached Qz15.entry_call start request_payload_declarations s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s pl ->
has_word s(strlit "si")si ->has_word s(strlit "np")base ->has_word s(strlit "nlen")n ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n heap_limit ->w2n base+w2n n<=w2n limit ->
evaluate(request_payload_declarations,s)=(Some(panSem.Return ret),t) ->
returned_input_cells t ret si pl (base+n2w 44)%w /\w2n((base+n2w 44)+n2w 32)%w+27<=w2n limit.
Proof.
intros M Site Sc Hp Si Np Len Gap Order Fit Room E.
destruct(declared_return_view _ _ _ _ _ _ _ _ _ Site E) as(v0 & t0 & Eval0 & Site0 & E0 & Mem0).
destruct(op_returns_word _ _ _ _ Eval0) as(lo & ->).
destruct(declared_return_view _ _ _ _ _ _ _ _ _ Site0 E0) as(v1 & t1 & Eval1 & Site1 & E1 & Mem1).
destruct(op_returns_word _ _ _ _ Eval1) as(hi & ->).
destruct(declared_return_view _ _ _ _ _ _ _ _ _ Site1 E1) as(v2 & t2 & Eval2 & Site2 & E2 & Mem2).
destruct(op_returns_word _ _ _ _ Eval2) as(rq & ->).
lazymatch type of E2 with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Old:forall k w,k<>strlit "o_rq" ->k<>strlit "o_vh" ->k<>strlit "o_pl" ->has_word s k w ->has_word b k w).
{ intros k w X Y Z H;unfold b;apply bind_other;[congruence|apply bind_other;[congruence|apply bind_other;congruence]]. }
assert(Lo:has_word b(strlit "o_pl")lo) by(unfold b;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]]).
assert(Hi:has_word b(strlit "o_vh")hi) by(unfold b;apply bind_other;[discriminate|apply bind_same]).
destruct(returned_request_slice start b t2 scratch lo hi rq n base limit si pl ret M Site2 Sc Hp
(Old (strlit "si") _ ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Si)
(Old (strlit "np") _ ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Np)
Lo Hi ltac:(apply bind_same) (Old (strlit "nlen") _ ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Len)
Gap Order Fit Room E2) as(Cells & Range);split;[eapply cells_at_same_memory;[exact(eq_trans Mem0(eq_trans Mem1 Mem2))|exact Cells]|exact Range].
Qed.
Theorem returned_request_coordinates {F}(start s t:state 64 F) p wit si ret:
reached Qz15.entry_call start request_coordinates s ->code s=guest_table ->has_word s(strlit "p")p ->
has_word s(strlit "si")si ->has_word s(strlit "o_npr")(n2w 16) ->has_word s(strlit "o_wit")wit ->
evaluate(request_coordinates,s)=(Some(panSem.Return ret),t) ->
exists u last,reached Qz15.entry_call start request_payload_declarations u /\
evaluate(request_payload_declarations,u)=(Some(panSem.Return ret),last) /\memory t=memory last /\globals u=globals s /\
has_word u(strlit "si")si /\has_word u(strlit "np")(p+n2w 16)%w /\has_word u(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(declared_return_view _ _ _ _ _ _ _ _ _ Site E) as(v & last & A & R & Run & M1).
cbn [eval extra.OPT_MMAP] in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v) in A;rewrite(proj1 WORD_ADD_0) in A;injection A as <-.
destruct(declared_return_view _ _ _ _ _ _ _ _ _ R Run) as(n & last2 & B & R2 & Run2 & M2).
lazymatch type of B with eval ?st _=_=>set(en:=st) in * end.
assert(Oe:has_word en(strlit "o_npr")(n2w 16)) by(apply bind_other;[discriminate|exact O]).
assert(We:has_word en(strlit "o_wit")wit) by(apply bind_other;[discriminate|exact W]).
cbn [eval extra.OPT_MMAP] in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n) in B;injection B as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st) in * end.
destruct(returning_sequence request_minimum request_payload_declarations bound last2 ret eq_refl Run2) as(u & Gate & Tail).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) request_minimum eq_refl bound u None C Gate) as D.
assert(K:forall key w,has_word bound key w ->has_word u key w) by(intros key w;unfold has_word;rewrite(Qz8e.framed_sound key request_minimum eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
repeat split;apply K;unfold bound,en;repeat first[apply bind_same|apply bind_other;[discriminate|]|assumption].
Qed.
End Qz627.

Module Qz628.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz626 Qz627 Qz612 Qz61d.
Theorem returned_allocated_input {F}(start s t:state 64 F) scratch p wit si (limit:word 64) ret:
mapped start ->reached Qz15.entry_call start input_record_allocation s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s si ->
has_word s(strlit "p")p ->has_word s(strlit "o_npr")(n2w 16) ->has_word s(strlit "o_wit")wit ->
w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit ->
evaluate(input_record_allocation,s)=(Some(panSem.Return ret),t) ->
returned_input_cells t ret si (heap_next si(n2w 96)) (p+n2w 60)%w /\w2n(p+n2w 92)%w+27<=w2n limit.
Proof.
intros M R Sc H P O W Low Fit Bound E;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Alloc & _ & Cont & Body & ->).
injection Args as <-;unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 96) val C eq_refl Alloc) as(h & Ptr & Room & Limit & -> & Mem & G) end.
change(heap_ptr_at s h) in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-;specialize(Room Fit).
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Room.
destruct(return_after_store _ _ _ _ _ _ Body) as(a & Put & Tail);destruct(store_keeps_bindings _ _ _ _ Put) as(La & Ga).
assert(Ra:reached Qz15.entry_call start request_coordinates a) by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->has_word s key w ->has_word a key w) by(intros key w Ne V;unfold has_word;rewrite La;apply bind_other;[congruence|exact V]).
assert(Si:has_word a(strlit "si")si) by(unfold has_word;rewrite La;apply bind_same).
destruct(returned_request_coordinates start a last p wit si ret Ra (proj1(path_mapped _ _ _ _ M Ra))
(Keep (strlit "p") _ ltac:(discriminate) P) Si (Keep (strlit "o_npr") _ ltac:(discriminate) O) (Keep (strlit "o_wit") _ ltac:(discriminate) W) Tail)
as(b & done_ & Rb & Run & MemLast & Gb & Sb & Np & Len).
assert(Globals:globals b=globals s |+ (strlit "heap_ptr",ValWord(heap_next si(n2w 96)))) by(rewrite Gb,Ga;exact G).
destruct(returned_request_header start b done_ scratch (wit-n2w 16)%w (p+n2w 16)%w limit si (heap_next si(n2w 96)) ret M Rb ltac:(rewrite Globals,FLOOKUP_UPDATE;exact Sc) ltac:(unfold heap_ptr_at;rewrite Globals,FLOOKUP_UPDATE;reflexivity) Sb Np Len Low Room Limit Bound Run) as(Cells & Range).
rewrite <-WORD_ADD_ASSOC,word_add_n2w in Cells;rewrite <-WORD_ADD_ASSOC,word_add_n2w,<-WORD_ADD_ASSOC,word_add_n2w in Range.
split;[apply(cells_at_same_memory done_ _ _ _ _ _ MemLast);exact Cells|exact Range].
Qed.
End Qz628.

Module Qz629.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz628 Qz626.
Theorem returned_outer_input {F}(start s t:state 64 F) scratch p n si (limit:word 64) ret:
mapped start ->reached Qz15.entry_call start outer_offset_site s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s si ->
has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
w2n p+w2n n<=w2n limit ->evaluate(outer_offset_site,s)=(Some(panSem.Return ret),t) ->
returned_input_cells t ret si (heap_next si(n2w 96)) (p+n2w 60)%w /\w2n(p+n2w 92)%w+27<=w2n limit.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(returning_sequence outer_check outer_bindings s t ret eq_refl E) as(a & Check & Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n]) by(cbn [extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(checked_slice_at_caller s a _ scratch (n2w 16) n 2 p limit C Args ltac:(lia) Check Room) as(wit & F0 & F1 & Bound).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) outer_check eq_refl s a _ C Check) as Data.
assert(G:globals a=globals s) by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G;exact Sc).
assert(Pa:has_word a(strlit "p")p) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "p") outer_check eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached Qz15.entry_call start outer_bindings a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
destruct(declared_return_view _ _ _ _ _ _ _ _ _ Ra Run) as(v & last & Read & R1 & Run1 & M1).
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word a (Var Global(strlit "ssz_offs")) scratch w Sca Read) as First;rewrite F0 in First;injection First as <-.
destruct(declared_return_view _ _ _ _ _ _ _ _ _ R1 Run1) as(val & last2 & Read2 & R2 & Run2 & M2).
lazymatch type of Read2 with eval ?st _=_=>set(b:=st) in * end.
destruct(scalar_load_word _ _ _ Read2) as(w & ->).
assert(Addr:eval b(offset_destination 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval b(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn [eval extra.OPT_MMAP];rewrite(Sca:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(read_cell_word b _ _ _ Addr Read2) as Second;change(memory a(scratch+n2w 8)%w=panSem.Word w) in Second;rewrite F1 in Second;injection Second as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Pe:has_word en(strlit "p")p) by(unfold en,b;apply bind_other;[discriminate|apply bind_other;[discriminate|exact Pa]]).
assert(O:has_word en(strlit "o_npr")(n2w 16)) by(unfold en,b;apply bind_other;[discriminate|apply bind_same]).
destruct(returned_allocated_input start en last2 scratch p wit si limit ret M R2 Sca ltac:(change(heap_ptr_at a si);unfold heap_ptr_at;rewrite G;exact Hp) Pe O ltac:(apply bind_same) Low Fit Bound Run2) as(Cells & Range);split;[exact(cells_at_same_memory last2 t _ _ _ _ (eq_trans M1 M2) Cells)|exact Range].
Qed.
End Qz629.

Module Qz62a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import Qz614 Qz629 Qz626.
Theorem returned_input_beneficiary {F}(start s t:state 64 F) scratch p n si (limit:word 64) ret:
mapped start ->reached Qz15.entry_call start (function_body guestFn_decode_stateless_input) s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s si ->
has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
w2n p+w2n n<=w2n limit ->evaluate((function_body guestFn_decode_stateless_input),s)=(Some(panSem.Return ret),t) ->
returned_input_cells t ret si (heap_next si(n2w 96)) (p+n2w 62)%w /\w2n(p+n2w 94)%w+27<=w2n limit.
Proof.
intros M R0 Sc Hp P Len Low Fit Room E0;pose proof(proj1(path_mapped _ _ _ _ M R0)) as C.
destruct(returning_sequence (input_prefix_command 0) (input_prefix_tail 1) s t ret eq_refl E0) as(s1 & H0 & E1).
assert(R1:reached Qz15.entry_call start (input_prefix_tail 1) s1) by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(returning_sequence (input_prefix_command 1) (input_prefix_tail 2) s1 t ret eq_refl E1) as(s2 & H1 & E2).
assert(R2:reached Qz15.entry_call start (input_prefix_tail 2) s2) by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(returning_sequence (input_prefix_command 2) (input_prefix_tail 3) s2 t ret eq_refl E2) as(s3 & H2 & E3).
assert(R3:reached Qz15.entry_call start (input_prefix_tail 3) s3) by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(returning_sequence (input_prefix_command 3) (input_prefix_tail 4) s3 t ret eq_refl E3) as(s4 & H3 & E4).
assert(R4:reached Qz15.entry_call start (input_prefix_tail 4) s4) by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(returning_sequence (input_prefix_command 4) (input_prefix_tail 5) s4 t ret eq_refl E4) as(s5 & H4 & E5).
assert(R5:reached Qz15.entry_call start (input_prefix_tail 5) s5) by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(returning_sequence (input_prefix_command 5) (input_prefix_tail 6) s5 t ret eq_refl E5) as(s6 & H5 & E6).
assert(R6:reached Qz15.entry_call start (input_prefix_tail 6) s6) by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(returning_sequence (input_prefix_command 6) (input_prefix_tail 7) s6 t ret eq_refl E6) as(s7 & H6 & E7).
assert(R7:reached Qz15.entry_call start (input_prefix_tail 7) s7) by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(passed_ssz_guard_state _ _ _ _ C H0) as(G & ->);destruct(passed_ssz_guard_state _ _ _ _ C H1) as(_ & ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))) in G;cbn [eval loc] in G;rewrite Len in G;cbn [ValWord word_cmp] in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64)) with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(assignment_state _ _ _ _ H2) as(v & V & ->);pose proof(increment_eval s(strlit "p")p(n2w 2) P) as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v) in V;rewrite Val in V;injection V as <-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s) in *.
assert(La:has_word a(strlit "len")n) by(apply bind_other;[discriminate|exact Len]).
destruct(assignment_state _ _ _ _ H3) as(v & V & ->);cbn [eval extra.OPT_MMAP] in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v) in V;injection V as <-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a) in *.
destruct(passed_ssz_guard_state b _ _ _ C H4) as(_ & ->).
destruct(store_keeps_bindings _ _ _ _ H5) as(L6 & G6);destruct(store_keeps_bindings _ _ _ _ H6) as(L7 & G7).
assert(Lb:has_word s7(strlit "len")(n-n2w 2)%w) by(unfold has_word;rewrite L7,L6;apply bind_same).
assert(Pb:has_word s7(strlit "p")(p+n2w 2)%w) by(unfold has_word;rewrite L7,L6;apply bind_other;[discriminate|apply bind_same]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit) by(rewrite frame_slot_offset by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64)) with 2;lia).
destruct(returned_outer_input start s7 t scratch (p+n2w 2)%w (n-n2w 2)%w si limit ret M R7 ltac:(rewrite G7,G6;exact Sc) ltac:(unfold heap_ptr_at;rewrite G7,G6;exact Hp) Pb Lb Low Fit Bound E7) as(Cells & Range).
rewrite <-WORD_ADD_ASSOC,word_add_n2w in Cells,Range;auto.
Qed.
End Qz62a.

Module Qz62b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Definition host_blob_binding:=match function_body guestFn_decode_host_input with Seq _ q=>q|_=>panLang.Skip end.
End Qz62b.

Module Qz62c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Lemma returning_tail_memory {F}(s t:state 64 F) f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|]u] eqn:Run;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.
Theorem returned_host_beneficiary input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached Qz15.entry_call start host_blob_binding s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
returned_input_cells t ret si (heap_next si(n2w 96)) (base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M R Hp Sc Low Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call) as(-> & Size & Hnew & Space & Limit & Snew) end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Cb:code b=guest_table) by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body) as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))]) by(exact(f_equal (fun a=>match a with Some v=>v|None=>[] end)(eq_sym Args2))).
subst args.
assert(Enter:Qz1d0.entry_call b (strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")] pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached Qz15.entry_call start pc2 (set_locals ls2(dec_clock b))) by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP guest_table(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(returned_input_beneficiary start entry end_ scratch base (n2w(LENGTH input)) (heap_next base(n2w(LENGTH input)+n2w 8)%w) (heap_next base(n2w(LENGTH input)+n2w 8)%w) ret M EndR (eq_trans Snew Sc) Hnew eq_refl eq_refl ltac:(lia) Limit ltac:(unfold guest_input_length in Space;lia) Run) as(Cells & Range) end.
split;[exact(cells_at_same_memory end_ last _ _ _ _ Mem Cells)|exact Range].
Qed.
End Qz62c.

Module Qz62d.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzf Qz1e Qzaf Qzc1 Qzed.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import ffi.
Import HostMemory.
Import SourceSemantics.
Import list.
Definition matches_host host(st:ffi_state HostMemory):=ffi_state_oracle st=sourceOracle /\ffi_state_ffi_state st=host.
Lemma mapped_read_matches host st config bytes next response:matches_host host st ->
call_FFI st(SharedMem MappedRead) config bytes=FFI_return next response ->matches_host host next.
Proof.
intros(Oracle & Data) Read;unfold call_FFI in Read;rewrite Oracle,Data in Read;cbn [sourceOracle sharedOracle] in Read.
change(negb(bool_decide(SharedMem MappedRead=ExtCall(strlit [])))) with true in Read;cbn iota in Read.
destruct(readHost _ _) in Read;[|discriminate Read];destruct(_=?_) in Read;[injection Read as <- <-;split;reflexivity|discriminate Read].
Qed.
Lemma shared_load_matches_host host vk key addr nb (s t:state 64 HostMemory) r:matches_host host(panSem.ffi s) ->
sh_mem_load vk key addr nb s=(r,t) ->matches_host host(panSem.ffi t).
Proof.
intros H E;unfold sh_mem_load in E;destruct(nb=?0) in E;destruct(classical_dec _) in E;try solve[injection E as <- <-;exact H].
all:destruct(call_FFI _ _ _ _) eqn:Read in E;injection E as <- <-;first[exact H|eapply mapped_read_matches;[exact H|exact Read]].
Qed.
Definition read_effect (initial:HostMemory) p := forall (s t:state 64 HostMemory) r,mapped s -> matches_host initial(panSem.ffi s) ->
evaluate(p,s)=(r,t) -> successful r -> matches_host initial(panSem.ffi t).
Definition read_call_effect (initial:HostMemory) f := forall (vs:list (panSem.v 64)) p ls sh,lookup_code guest_table f vs=Some(p,(ls,sh)) ->
forall (s t:state 64 HostMemory) v,mapped s -> matches_host initial(panSem.ffi s) -> evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) -> matches_host initial(panSem.ffi t).
Definition read_env initial allow := forall f,allow f=true -> read_call_effect initial f.
Import finite_map.
Import string.

Definition inert_read (p:prog 64) := match p with
| ShMemLoad _ _ _ _|Assign _ _ _|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|
panLang.Return _|Raise _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Fixpoint read_check (allow:mlstring->bool) (p:prog 64) := match p with
| Seq a b|If _ a b=>read_check allow a && read_check allow b
| Dec _ _ _ b|While _ b=>read_check allow b
| DecCall _ _ f _ b=>allow f && read_check allow b
| panLang.Call (Some(None,None)) f _|panLang.Call None f _=>allow f
| panLang.Call (Some(Some(k,key),None)) f _=>allow f
| _=>inert_read p end.
Lemma inert_host_read initial p : inert_read p=true -> read_effect initial p.
Proof.
destruct p;cbn [inert_read];try discriminate;
intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
try solve[repeat match type of E with context[match eval _ _ with _=>_ end]=>destruct(eval _ _) as[[[addr]| | ]|] eqn:V in E;try solve[injection E as <- <-;exact A] end;destruct(lookup_kvar _ _ _) as[[[w]| | ]|] in E;try solve[injection E as <- <-;exact A];eapply shared_load_matches_host;[exact A|exact E]];
repeat first [solve [injection E as <- <-;exact A]|

match type of E with context [match ?x with _=>_ end]=>destruct x end].
all: injection E as <- <-;destruct v;exact A.
Qed.

Lemma while_host_read initial g b : read_effect initial b -> read_effect initial (While g b).
Proof.
intros P s;remember (clock s) as fuel eqn:K;revert s K;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (eval s g) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (bool_decide _);[injection E as <- <-;exact A|].
destruct (clock s=?0) eqn:Z;[injection E as <- <-;exact A|apply N.eqb_neq in Z].
destruct (evaluate(b,dec_clock s)) as [o u] eqn:B;pose proof (evaluate_clock _ _ _ _ B) as Le;cbn [dec_clock clock set_clock] in Le.
destruct o as [exit|];[destruct exit|];try solve [injection E as <- <-;eapply (P (dec_clock s) _ _ M A B);exact Ok || exact I];try solve [injection E as <- <-;contradiction].
all: exact (IH (clock u) ltac:(lia) u eq_refl t r (mapped_preserved _ _ _ _ B M) (P (dec_clock s) _ _ M A B I) E Ok).
Qed.

Lemma read_check_sound initial allow : read_env initial allow -> forall p,read_check allow p=true -> read_effect initial p.
Proof.
intros Env p;induction p;cbn [read_check];try apply inert_host_read;try apply IHp;try (intros Check;apply while_host_read,IHp,Check).
all: intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- destruct (eval st e);[|injection E as <- <-;exact A];destruct (bool_decide _);[|injection E as <- <-;exact A].
destruct (evaluate(p,_)) as [o u] eqn:B;injection E as <- <-;match type of B with evaluate(_,?u0)=_=>exact (IHp Check u0 _ _ M A B Ok) end.
- apply Bool.andb_true_iff in Check as [CL CR];destruct (evaluate(p1,st)) as [[r1|] u] eqn:B;[injection E as <- <-;exact (IHp1 CL _ _ _ M A B Ok)|].
exact (IHp2 CR _ _ _ (mapped_preserved _ _ _ _ B M) (IHp1 CL _ _ _ M A B I) E Ok).
- apply Bool.andb_true_iff in Check as [CL CR];destruct (eval st e) as [[[w]| | ]|];try solve [injection E as <- <-;exact A].
destruct (negb _);[exact (IHp1 CL _ _ _ M A E Ok)|exact (IHp2 CR _ _ _ M A E Ok)].
- destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A];rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as [[[[kind key]|] [handler|]]|];try destruct handler as [tag [slot handler]];cbn [inert_read] in Check;try discriminate Check.
all: destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
all: pose proof (Env _ Check _ _ _ _ L (dec_clock st) u _ M A B) as Post;destruct (negb _);try destruct (is_valid_value _ _ _ _);injection E as <- <-;first [exact Post|destruct kind;exact Post].
- apply Bool.andb_true_iff in Check as [C1 C2];destruct (extra.OPT_MMAP _ _);[|injection E as <- <-;exact A].
rewrite (proj1 M) in E;destruct (lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|injection E as <- <-;exact A].
destruct (clock st=?0);[injection E as <- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct (evaluate(pc,_)) as [[exit|] u] eqn:B;[destruct exit|];try solve [injection E as <- <-;contradiction].
destruct (_ && _)%bool;[|injection E as <- <-;contradiction];destruct (evaluate(p,_)) as [o z] eqn:Tail;injection E as <- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact (IHp C2 tail_state _ _ (mapped_preserved _ _ _ _ B M) (Env _ C1 _ _ _ _ L (dec_clock st) _ _ M A B) Tail Ok) end.
Qed.

Import finite_map.
Import string.
Definition add_host_reader (allow:mlstring->bool) f :=
match FLOOKUP guest_table f with
| Some (_,(p,_))=>if read_check allow p then fun name=>if decide (name=f) then true else allow name else allow
| None=>allow end.
Lemma extend_read_env initial allow f : read_env initial allow -> read_env initial (add_host_reader allow f).
Proof.
intros Env;unfold add_host_reader;destruct (FLOOKUP guest_table f) as [[args [body sh]]|] eqn:Decl;[|exact Env].
destruct (read_check allow body) eqn:Check;[|exact Env].
intros name;destruct (decide (name=f)) as [->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact (read_check_sound initial allow Env body Check st t _ M A Run I) end.
Qed.
Definition precheck_helpers:=map strlit ["ssz_fail";"ssz_check_offsets";"host_input_byte";"host_input_le32";"precheck_host_ssz_header"].
Definition host_readers:=fold_left add_host_reader precheck_helpers (fun _=>false).
Lemma host_readers_sound host:read_env host host_readers.
Proof. apply(fold_property add_host_reader (read_env host) (extend_read_env host));intros f Bad;discriminate Bad. Qed.
End Qz62d.

Module Qz62e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62d Qz1c5 Qz257.
Definition precheck_allowed f:=existsb(fun k=>bool_decide(f=k)) precheck_helpers.
Lemma precheck_closed key:forallb(entry_ok key precheck_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem host_precheck_globals {F}(s t:state 64 F) key:code s=guest_table ->evaluate(pre_call,s)=(None,t) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E;exact(run_keeps_key key precheck_allowed(precheck_closed key)(pre_call,s) C eq_refl _ _ E). Qed.
Theorem host_precheck_input host(s t:state 64 HostMemory):mapped s ->matches_host host(panSem.ffi s) ->
evaluate(pre_call,s)=(None,t) ->matches_host host(panSem.ffi t).
Proof. intros M Matches E;exact(read_check_sound host _ (host_readers_sound host) pre_call eq_refl s t None M Matches E Logic.I). Qed.
End Qz62e.

Module Qz62f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Theorem guest_decoder_beneficiary input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached Qz15.entry_call start (function_body guestFn_decode_host_input) s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((function_body guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
returned_input_cells t ret si (heap_next si(n2w 96)) (base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M R Hp Sc Gap Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R) as Ms.
destruct(returning_sequence pre_call host_blob_binding s t ret eq_refl E) as(a & Pre & Tail).
assert(Ra:reached Qz15.entry_call start host_blob_binding a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(host_precheck_input (guestHostMemory input) s a Ms (conj Oracle Host) Pre) as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre) as(_ & Shared & _).
exact(returned_host_beneficiary input start a t base scratch ret M Ra ltac:(unfold heap_ptr_at;rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Hp) ltac:(rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Sc) Gap Fit Align Oa Ha (eq_trans Shared Dom) Tail).
Qed.
End Qz62f.

Module Qz630.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Theorem main_decoded_beneficiary input(start s t:state 64 HostMemory)base scratch:
mapped start ->reached Qz15.entry_call start input_call s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(input_call,s)=(None,t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
has_word t(strlit "si")si /\memory t si=panSem.Word(heap_next si(n2w 96)) /\
memory t(heap_next si(n2w 96))=panSem.Word(base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M Site Hp Sc Gap Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site)) as C.
unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _) as[[pc [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[exit|]u] eqn:Run;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:Qz1d0.entry_call s (strlit "decode_host_input") [] pc ls sh) by(exists [];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached Qz15.entry_call start pc en) by(eapply reached_child;[exact Site|eapply called_run;exact Entry]) end.
rewrite C in L;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ host_decode_decl L) as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(guest_decoder_beneficiary input start en u base scratch rv M At Hp Sc Gap Fit Al O H Dom Run) as((Eq & Obj & Raw) & Bound);subst rv end.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
split;[apply bind_same|exact(conj Obj(conj Raw Bound))].
- destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(ends_path_sound decode_handler);[reflexivity|exact E].
Qed.
End Qz630.

Module Qz631.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz619.
Definition ssz_workspace {F}(s:state 64 F):=exists scratch,
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\allocated_through(w2n scratch+32)(globals s).
Definition ssz_initial_guard:=match function_body guestFn_ssz_init with Seq g _=>g|_=>panLang.Skip end.
Definition ssz_after_offsets:=match function_body guestFn_ssz_init with Seq _ (Seq _ (Seq _ q))=>q|_=>panLang.Skip end.
Definition ssz_allocation_allow f:=bool_decide(f=strlit "alloc" \/ f=strlit "trap_with").
Lemma ssz_allocations_preserve_offsets:forallb(entry_ok(strlit "ssz_offs")ssz_allocation_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_ssz_workspace {F}(s t:state 64 F) ret:mapped s ->ssz_workspace s ->
evaluate(function_body guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->ssz_workspace t.
Proof.
intros M (old & S & hp & H & Gap & Fit) E.
change(evaluate(Seq ssz_initial_guard (Seq(allocate_global_bytes(strlit "ssz_len_chunk")32)(Seq(allocate_global_bytes(strlit "ssz_offs")64)ssz_after_offsets)),s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(ssz_initial_guard,s)) as[r a] eqn:Guard in E.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2) ssz_initial_guard eq_refl s a r (proj1 M) Guard) as Data.
destruct r as[r|] in E,Guard,Data.
{ injection E as _ <-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(mapped_preserved _ _ _ _ Guard M) as Ma;destruct(returning_sequence(allocate_global_bytes(strlit "ssz_len_chunk")32) _ a t ret eq_refl E) as(b & First & E1).
destruct(returning_sequence(allocate_global_bytes(strlit "ssz_offs")64) _ b t ret eq_refl E1) as(c & Second & Tail).
destruct(allocate_global_layout a b _ 32 hp (proj1 Ma) ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H) Fit eq_refl First) as(Room1 & Hi1 & _ & G1).
set(scratch:=heap_next hp(n2w 32)) in *;pose proof(mapped_preserved _ _ _ _ First Ma) as Mb.
destruct(allocate_global_layout b c _ 64 scratch (proj1 Mb) ltac:(rewrite G1,!FLOOKUP_UPDATE;reflexivity) Hi1 eq_refl Second) as(Room2 & Hi2 & _ & G2).
pose proof(mapped_preserved _ _ _ _ Second Mb) as Mc.
assert(Floor:allocated_through(w2n scratch+32)(globals c)) by(exists(heap_next scratch(n2w 64));split;[rewrite G2,!FLOOKUP_UPDATE;reflexivity|lia]).
exists scratch;split.
- rewrite(run_keeps_key _ _ ssz_allocations_preserve_offsets (ssz_after_offsets,c) (proj1 Mc) eq_refl _ _ Tail);change(FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch));rewrite G2,FLOOKUP_UPDATE;reflexivity.
- exact(credit_check_sound _ (unrelated_heap_floor _) allocator_only (allocator_heap_floor _) ssz_after_offsets eq_refl c t _ Mc Floor Tail Logic.I).
Qed.
End Qz631.

Module Qz632.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Fixpoint declared_literal key (prior:option(word 64))(ds:list(decl 64)):=match ds with
|[]=>prior
|panLang.Decl _ name e::tail=>declared_literal key (if decide(key=name) then match e with panLang.Const w=>Some w|_=>None end else prior) tail
|_::tail=>declared_literal key prior tail end.
Lemma installed_literal {F} key ds (s t:state 64 F) prior:
(forall w,prior=Some w ->FLOOKUP(globals s)key=Some(ValWord w)) ->
evaluate_decls s ds=Some t ->forall w,declared_literal key prior ds=Some w ->FLOOKUP(globals t)key=Some(ValWord w).
Proof.
revert s prior;induction ds as[|d ds IH];intros s prior Before E w Quote.
- injection E as <-;exact(Before w Quote).
- rewrite evaluate_decls_cons_cases in E;destruct d;cbn [declared_literal] in Quote;
try solve[destruct(andb _ _) in E;[refine(IH _ _ _ E w Quote);exact Before|discriminate E]|exact(IH s prior Before E w Quote)].
destruct(eval _ _) as[v|] eqn:V in E;[|discriminate E];destruct(bool_decide _) in E;[|discriminate E].
refine(IH _ _ _ E w Quote);cbn [set_globals globals];intros x Lit;rewrite FLOOKUP_UPDATE.
destruct(decide _) as[Same|Different].
+ subst.
lazymatch type of V with eval _ ?e=_=>destruct e;try discriminate Lit end;injection Lit as <-;destruct(decide(m=m));[exact(eq_sym V)|congruence].
+ destruct(decide _) as[Eq|Ne];[congruence|apply Before,Lit].
Qed.
Theorem initial_ssz_offset_literal {F}(s t:state 64 F):
evaluate_decls s guestAst=Some t ->FLOOKUP(globals t)(strlit "ssz_offs")=Some(ValWord(n2w 0)).
Proof. intro E;refine(installed_literal _ guestAst s t None _ E _ _);[intros w Bad;discriminate Bad|vm_compute;reflexivity]. Qed.
End Qz632.

Module Qz633.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462.
Import Qz5f0 Qz1e2 Qz432 Qz428 Qz5d7 Qz5d6.
Definition after_memory_init(f:funname):=negb(bool_decide(f=strlit "main")).
Example permanent_sponge_checks:
forallb(excluded_entry mem_init_mark after_memory_init)(functions guestAst)=true /\
excludes_site mem_init_mark after_memory_init after_sponge_startup=true /\
check_marks [] after_sponge_startup=true /\writes_other_heap after_sponge_startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma post_sponge_cursor {F}(s a b c:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->evaluate(first_initializer,s)=(None,a) ->
evaluate(sha_start,a)=(None,b) ->evaluate(sponge_start,b)=(None,c) ->
allocated_through(w2n sponge_frontier)(globals c).
Proof.
intros M Base Mem Sha Sponge.
pose proof(mapped_preserved _ _ _ _ Mem M) as Ma;pose proof(mapped_preserved _ _ _ _ Sha Ma) as Mb.
pose proof(mem_start_pointer s a (proj1 M) Mem) as Hp;rewrite Base in Hp.
pose proof(sha_start_pointer a b _ (proj1 Ma) Hp ltac:(vm_compute;discriminate) Sha) as Hb.
destruct(ordinary_call_exit _ _ _ _ _ Sponge Logic.I) as(vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "keccak_init")=Some([],(function_body guestFn_keccak_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
destruct(keccak_init_layout (set_locals ls(dec_clock b)) z _ val (proj1 Mb) Hb ltac:(vm_compute;discriminate) Call) as(_ & Ptr & _).
exists sponge_frontier;split;[exact Ptr|split;[apply N.le_refl|vm_compute;discriminate]].
Qed.
Theorem transaction_permanent_floor {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
transaction_array_mark p=true ->reached Qz15.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_arrays first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_arrays sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_arrays sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qz633.

Module Qz634.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462.
Import Qz5f0 Qz1e2 Qz432 Qz428 Qz5d7 Qz5d6.
Import Qz631 Qz632 Qz633 Qz350 Qz14.
Definition ssz_start:prog 64:=discard "ssz_init" [].
Definition after_ssz_startup:=match after_sponge_startup with Seq _ tail=>tail|_=>panLang.Skip end.
Definition decode_mark:=invokes_name(strlit "decode_host_input").
Definition before_ssz_calls f:=existsb(fun k=>bool_decide(f=k))(map strlit ["mem_init";"sha256_init";"keccak_init";"alloc";"trap_with"]).
Definition through_ssz_calls f:=bool_decide(f=strlit "ssz_init")||before_ssz_calls f.
Definition after_ssz_calls(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "ssz_init")).
Example workspace_path_checks:
forallb(excluded_entry decode_mark through_ssz_calls)(functions guestAst)=true /\
forallb(entry_ok(strlit "ssz_offs")before_ssz_calls)(functions guestAst)=true /\
forallb(entry_ok(strlit "ssz_offs")after_ssz_calls)(functions guestAst)=true /\
keeps_key(strlit "ssz_offs")after_ssz_calls after_ssz_startup=true /\
forallb(excluded_entry decode_mark Qz5d5.writer_family)(functions guestAst)=true /\
excludes_site mem_init_mark after_memory_init after_ssz_startup=true /\
check_marks [] after_ssz_startup=true /\writes_other_heap after_ssz_startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma skip_before_decode {F} a b(s dest:state 64 F)p:code s=guest_table ->excludes_site decode_mark through_ssz_calls a=true ->
decode_mark p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C X Mark Visit;destruct(reach_first _ _ _ _ Visit) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 workspace_path_checks) _ _ _ _ C X Tail);congruence|eauto].
Qed.
Theorem decoder_workspace_reached {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->
decode_mark p=true ->reached Qz15.entry_call s p u ->ssz_workspace u.
Proof.
intros M Base Initial Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_decode first_initializer _ entry u p C eq_refl Mark Tail) as(a & Mem & T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem) C) as Ca.
destruct(skip_before_decode sha_start _ a u p Ca eq_refl Mark T1) as(b & Sha & T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha) Ca) as Cb.
destruct(skip_before_decode sponge_start _ b u p Cb eq_refl Mark T2) as(c & Sponge & T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge) Cb) as Cc.
destruct(skip_before_decode ssz_start after_ssz_startup c u p Cc eq_refl Mark T3) as(d & SSZ & T4).
destruct workspace_path_checks as(_ & Pre & Post & PostSafe & Ex & NoInit & Marks & Pure).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord(n2w 0))).
{ pose proof(run_keeps_key _ _ Pre (sponge_start,b) Cb eq_refl _ _ Sponge) as Z3.
pose proof(run_keeps_key _ _ Pre (sha_start,a) Ca eq_refl _ _ Sha) as Z2.
pose proof(run_keeps_key _ _ Pre (first_initializer,entry) C eq_refl _ _ Mem) as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as(hp & Hp & Lo & Hi).
assert(Old:ssz_workspace c) by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n heap_limit);change(2701132496<=w2n hp) in Lo;lia]]).
destruct(ordinary_call_exit _ _ _ _ _ SSZ Logic.I) as(vs2 & pc & ls2 & sh2 & rv & z & Args2 & Look & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "ssz_init")=Some([],(function_body guestFn_ssz_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cc Fn Look) as ->.
assert(Mc:mapped c) by(exact(mapped_preserved _ _ _ _ Sponge (mapped_preserved _ _ _ _ Sha (mapped_preserved _ _ _ _ Mem M)))).
destruct(initialized_ssz_workspace (set_locals ls2(dec_clock c)) z rv Mc Old Run) as(scratch & Sc & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) Cc) as Cz.
set(d:=set_locals(locals c)z) in T4.
exists scratch;split;[rewrite(proj2(reached_keeps_key _ _ Post after_ssz_startup d p u Cz PostSafe T4));exact Sc|].
refine(runtime_heap_floor after_ssz_startup d (w2n scratch+32) Cz _ decode_mark Ex Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_ssz_startup d q y Cz NoInit Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End Qz634.

Module Qz635.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz634 Qz211 Qz210 Qz633 Qz459.
Definition decoder_call_exclusion:=forallb(excluded_entry decode_mark after_memory_init)(functions guestAst)=true.
Lemma checked_decoder_exclusion:decoder_call_exclusion.
Proof. vm_compute;reflexivity. Qed.
Lemma decoder_excluded {F} p(s u:state 64 F):code s=guest_table ->excludes_site decode_mark after_memory_init p=true ->
reached p s input_call u ->False.
Proof. intros C X R;pose proof(excluded_reach _ _ checked_decoder_exclusion _ _ _ _ C X R) as Bad;discriminate Bad. Qed.
Definition decoder_observes_ffi(p:prog 64):=forall F(s u:state 64 F),mapped s ->reached p s input_call u ->panSem.ffi u=panSem.ffi s.
Lemma observe_seq_right p q:excludes_site decode_mark after_memory_init p=true ->host_check startup_host_allow p=true ->
decoder_observes_ffi q ->decoder_observes_ffi(Seq p q).
Proof.
intros X Safe Tail F s u M R;destruct(reach_first _ _ _ _ R) as[(Bad & _)|(b & t & Edge & More)];[discriminate Bad|].
inversion Edge;subst;[exfalso;eapply decoder_excluded;[exact(proj1 M)|exact X|exact More]|].
match goal with Run:evaluate(p,s)=(None,?a) |- _=>exact(eq_trans(Tail F a u (mapped_preserved _ _ _ _ Run M) More)(host_check_sound _ _ (startup_host_sound (panSem.ffi s)) p Safe s a None M eq_refl Run Logic.I)) end.
Qed.
Lemma observe_declaration k sh e q:decoder_observes_ffi q ->decoder_observes_ffi(Dec k sh e q).
Proof.
intros Tail F s u M R;destruct(reach_first _ _ _ _ R) as[(Bad & _)|(b & t & Edge & More)];[discriminate Bad|].
inversion Edge;subst;lazymatch type of More with reached _ ?st _ _=>exact(Tail F st u M More) end.
Qed.
Lemma observe_alloc k sh args q:decoder_observes_ffi q ->decoder_observes_ffi(DecCall k sh(strlit "alloc")args q).
Proof.
intros Tail F s u M R;destruct(reach_first _ _ _ _ R) as[(Bad & _)|(b & t & Edge & More)];[discriminate Bad|].
inversion Edge;subst.
- match goal with En:Qz1d0.entry_call s _ _ _ _ _ |- _=>exfalso;lazymatch type of More with reached ?body ?en _ _=>exact(decoder_excluded body en u (proj1 M) (excluded_body _ _ checked_decoder_exclusion _ _ _ _ _ _ (proj1 M) En eq_refl) More) end end.
- lazymatch goal with En:Qz1d0.entry_call s _ _ ?pc _ _ |- _=>
destruct En as(vs & Args & Look & _);rewrite(proj1 M) in Look;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ alloc_lookup_fields Look) as Eq;subst pc end.
lazymatch goal with Run:evaluate(function_body guestFn_alloc,?st)=(Some(panSem.Return ?v),?z) |- _=>lazymatch type of More with reached _ ?bound _ _=>exact(eq_trans(Tail F bound u (mapped_preserved _ _ _ _ Run M) More)(alloc_return_ffi st z v (proj1 M) Run)) end end.
Qed.
Lemma input_call_observes_ffi:decoder_observes_ffi input_call.
Proof.
intros F s u M R;destruct(reach_first _ _ _ _ R) as[(_ & <-)|(p & t & Edge & More)];[reflexivity|].
inversion Edge;subst.
- match goal with En:Qz1d0.entry_call s _ _ _ _ _ |- _=>exfalso;lazymatch type of More with reached ?body ?en _ _=>exact(decoder_excluded body en u (proj1 M) (excluded_body _ _ checked_decoder_exclusion _ _ _ _ _ _ (proj1 M) En eq_refl) More) end end.
- exfalso;eapply decoder_excluded;[|exact(eq_refl:excludes_site decode_mark after_memory_init decode_handler=true)|exact More].
exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root input_call s) Edge)).
Qed.
Lemma observed_main_suffix:decoder_observes_ffi(Seq input_call after_decode).
Proof.
intros F s u M R;destruct(reach_first _ _ _ _ R) as[(Bad & _)|(p & t & Edge & More)];[discriminate Bad|];inversion Edge;subst.
- exact(input_call_observes_ffi F _ u M More).
- exfalso;eapply decoder_excluded;[|exact(eq_refl:excludes_site decode_mark after_memory_init after_decode=true)|exact More].
exact(path_code _ _ (proj1 M) _ _ (reached_child _ _ _ _ _ _ (reached_root (Seq input_call after_decode) s) Edge)).
Qed.
Theorem main_observes_host:decoder_observes_ffi(function_body guestFn_main).
Proof. repeat first[exact observed_main_suffix|apply observe_seq_right;[reflexivity|vm_compute;reflexivity|]|apply observe_alloc|apply observe_declaration]. Qed.
End Qz635.

Module Qz636.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz634.
Example decoder_init_exclusion:forallb(excluded_entry decode_mark init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_writer_exclusion:forallb(excluded_entry decode_mark Qz463.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem source_decoder_heap {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
decode_mark p=true ->reached Qz15.entry_call s p u ->heap_in_range u.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq first_initializer after_mem_init)x p u) in Tail end.
destruct(reach_first _ _ _ _ Tail) as [(<- & <-)|(q & t & Edge2 & More)];[discriminate|].
inversion Edge2;subst.
- pose proof(excluded_reach decode_mark init_only decoder_init_exclusion first_initializer (set_locals ls(dec_clock s)) p u (proj1 M) eq_refl More);congruence.
- lazymatch goal with Init:evaluate(first_initializer,?st)=(None,?a) |- _=>
pose proof(first_initializer_arenas st a M Base Init) as (hp & fp & sp & (Ptr & _) & Lo & Hi & _ & _ & _ & Align & _);
pose proof(evaluate_invariants _ _ _ _ Init) as (_ & _ & _ & _ & BaseA & _);
assert(InitRange:heap_in_range a) by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));
assert(C:code a=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));
assert(B:base_addr a=n2w sourceBase) by(exact(eq_trans BaseA Base));
assert(Rel:releases_in_range_from after_mem_init a 0) by
(apply(all_release_values_valid after_mem_init a C post_init_marks);intros lower Sites k sh tail inner Visit Low;
exact(reached_heap_observer after_mem_init a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));
exact(generic_heap_observer after_mem_init a 0 C B Rel decode_mark decoder_writer_exclusion InitRange post_init_heap_frame p u More Mark (N.le_0_l _)) end.
Qed.
End Qz636.

Module Qz637.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz5f0.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit
["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(excluded_entry transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz637.

Module Qz638.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz610 Qza1 Qz627 Qz626 Qz60e Qz628 Qz1d1 Qzd6 Qzc7 Qz99 Qz8a.
Lemma declared_data_view {F} k sh e q root(start s t:state 64 F) ret:
reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->
exists v u,eval s e=Some v /\reached root start q(set_var k v s) /\evaluate(q,set_var k v s)=(Some(panSem.Return ret),u) /\memory_globals t=memory_globals u.
Proof.
intros R Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & u & Ev & Body & ->).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ R Run) as(v2 & u2 & Ev2 & Sh & At & Body2).
rewrite Ev in Ev2;injection Ev2 as <-;exists v,u;auto.
Qed.
Lemma payload_offset_context {F}(start s t:state 64 F) si np len ret:
reached Qz15.entry_call start request_payload_declarations s ->has_word s(strlit "si")si ->has_word s(strlit "np")np ->
has_word s(strlit "nlen")len ->evaluate(request_payload_declarations,s)=(Some(panSem.Return ret),t) ->
exists u last lo vh rq,reached Qz15.entry_call start payload_offsets_site u /\evaluate(payload_offsets_site,u)=(Some(panSem.Return ret),last) /\
memory_globals t=memory_globals last /\globals u=globals s /\has_word u(strlit "si")si /\has_word u(strlit "np")np /\has_word u(strlit "nlen")len /\
has_word u(strlit "o_pl")lo /\has_word u(strlit "o_vh")vh /\has_word u(strlit "o_rq")rq.
Proof.
intros Site Si Np Len E;destruct(declared_data_view _ _ _ _ _ _ _ _ _ Site E) as(v0 & t0 & V0 & R0 & E0 & D0);destruct(op_returns_word _ _ _ _ V0) as(lo & ->).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R0 E0) as(v1 & t1 & V1 & R1 & E1 & D1);destruct(op_returns_word _ _ _ _ V1) as(vh & ->).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R1 E1) as(v2 & t2 & V2 & R2 & E2 & D2);destruct(op_returns_word _ _ _ _ V2) as(rq & ->).
lazymatch type of E2 with evaluate(_,?u)=_=>exists u,t2,lo,vh,rq end.
split;[exact R2|];split;[exact E2|];split;[exact(eq_trans D0(eq_trans D1 D2))|];split;[reflexivity|].
repeat split;repeat first[apply bind_same|apply bind_other;[discriminate|]|assumption].
Qed.
End Qz638.

Module Qz639.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz610 Qza1 Qz627 Qz626 Qz628 Qz1d1 Qzd6 Qzc7 Qz99 Qz8a.
Import Qzb0 Qz638 Qz611 Qz612 Qz2ef Qz2c1 Qz163 Qz61d Qz9b Qz9d Qz1a0.
Import Qz2c0 Qz12c Qz613 Qz60e Qz60c Qz1dd Qz96 Qz202 Qz604 Qz603.
Import Qzb1 Qz614.
Definition stateless_decoder_body:=function_body guestFn_decode_stateless_input.
Theorem outer_decoder_context {F}(start s t:state 64 F) scratch p n si (limit:word 64) ret:
mapped start ->reached Qz15.entry_call start stateless_decoder_body s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s si ->
has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n p+w2n n<=w2n limit ->
evaluate(stateless_decoder_body,s)=(Some(panSem.Return ret),t) ->
exists u,reached Qz15.entry_call start outer_offset_site u /\evaluate(outer_offset_site,u)=(Some(panSem.Return ret),t) /\globals u=globals s /\
has_word u(strlit "p")(p+n2w 2)%w /\has_word u(strlit "len")(n-n2w 2)%w /\w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit.
Proof.
intros M R0 Sc Hp P Len Room E0;pose proof(proj1(path_mapped _ _ _ _ M R0)) as C.
destruct(returning_sequence (input_prefix_command 0) (input_prefix_tail 1) s t ret eq_refl E0) as(s1 & H0 & E1).
assert(R1:reached Qz15.entry_call start (input_prefix_tail 1) s1) by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(returning_sequence (input_prefix_command 1) (input_prefix_tail 2) s1 t ret eq_refl E1) as(s2 & H1 & E2).
assert(R2:reached Qz15.entry_call start (input_prefix_tail 2) s2) by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(returning_sequence (input_prefix_command 2) (input_prefix_tail 3) s2 t ret eq_refl E2) as(s3 & H2 & E3).
assert(R3:reached Qz15.entry_call start (input_prefix_tail 3) s3) by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(returning_sequence (input_prefix_command 3) (input_prefix_tail 4) s3 t ret eq_refl E3) as(s4 & H3 & E4).
assert(R4:reached Qz15.entry_call start (input_prefix_tail 4) s4) by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(returning_sequence (input_prefix_command 4) (input_prefix_tail 5) s4 t ret eq_refl E4) as(s5 & H4 & E5).
assert(R5:reached Qz15.entry_call start (input_prefix_tail 5) s5) by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(returning_sequence (input_prefix_command 5) (input_prefix_tail 6) s5 t ret eq_refl E5) as(s6 & H5 & E6).
assert(R6:reached Qz15.entry_call start (input_prefix_tail 6) s6) by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(returning_sequence (input_prefix_command 6) (input_prefix_tail 7) s6 t ret eq_refl E6) as(s7 & H6 & E7).
assert(R7:reached Qz15.entry_call start (input_prefix_tail 7) s7) by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(passed_ssz_guard_state _ _ _ _ C H0) as(G & ->);destruct(passed_ssz_guard_state _ _ _ _ C H1) as(_ & ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))) in G;cbn [eval loc] in G;rewrite Len in G;cbn [ValWord word_cmp] in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64)) with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(assignment_state _ _ _ _ H2) as(v & V & ->);pose proof(increment_eval s(strlit "p")p(n2w 2) P) as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v) in V;rewrite Val in V;injection V as <-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s) in *.
assert(La:has_word a(strlit "len")n) by(apply bind_other;[discriminate|exact Len]).
destruct(assignment_state _ _ _ _ H3) as(v & V & ->);cbn [eval extra.OPT_MMAP] in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v) in V;injection V as <-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a) in *.
destruct(passed_ssz_guard_state b _ _ _ C H4) as(_ & ->).
destruct(store_keeps_bindings _ _ _ _ H5) as(L6 & G6);destruct(store_keeps_bindings _ _ _ _ H6) as(L7 & G7).
assert(Lb:has_word s7(strlit "len")(n-n2w 2)%w) by(unfold has_word;rewrite L7,L6;apply bind_same).
assert(Pb:has_word s7(strlit "p")(p+n2w 2)%w) by(unfold has_word;rewrite L7,L6;apply bind_other;[discriminate|apply bind_same]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit) by(rewrite frame_slot_offset by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64)) with 2;lia).
exists s7;split;[exact R7|];split;[exact E7|];split;[rewrite G7,G6;reflexivity|];auto.
Qed.
End Qz639.

Module Qz63a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz639 Qz11d.
Definition stateless_input_bytes input (start final:state 64 HostMemory) base scratch:=
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
exists entry last ret,reached Qz15.entry_call start stateless_decoder_body entry /\
evaluate(stateless_decoder_body,entry)=(Some(panSem.Return ret),last) /\memory final=memory last /\
has_word entry(strlit "p")base /\has_word entry(strlit "len")(n2w(LENGTH input)) /\
FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) /\heap_ptr_at entry si /\
input_window entry base input 0 (guest_input_length input) /\
w2n scratch+32<=w2n base /\w2n base+guest_input_length input+8<=w2n si /\w2n si<=w2n heap_limit /\guest_input_length input<=134217712.
Theorem returning_input_bytes input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached Qz15.entry_call start host_blob_binding s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
be s=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
stateless_input_bytes input start t base scratch.
Proof.
intros M R Hp Sc Low Fit BE Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(proj2(returned_input_bytes input base en z val C Hp Al BE Oracle Host Dom Call)) as Bytes;destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call) as(-> & Size & Hnew & Space & Limit & Snew) end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Cb:code b=guest_table) by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body) as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))]) by(exact(f_equal (fun a=>match a with Some v=>v|None=>[] end)(eq_sym Args2))).
subst args.
assert(Enter:Qz1d0.entry_call b (strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")] pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached Qz15.entry_call start pc2 (set_locals ls2(dec_clock b))) by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP guest_table(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>exists entry,end_,ret end.
split;[exact EndR|];split;[exact Run|];split;[exact Mem|];split;[reflexivity|];split;[reflexivity|].
split;[exact(eq_trans Snew Sc)|];split;[exact Hnew|];split;[exact Bytes|];repeat split;assumption.
Qed.
End Qz63a.

Module Qz63b.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz610 Qza1 Qz627 Qz626 Qz628 Qz1d1 Qzd6 Qzc7 Qz99 Qz8a.
Import Qzb0 Qz638 Qz611 Qz612 Qz2ef Qz2c1 Qz163 Qz61d Qz9b Qz9d Qz1a0.
Import Qz2c0 Qz12c Qz613 Qz60e Qz60c Qz1dd Qz96 Qz202 Qz604 Qz603.
Import Qzb1 Qz614.
Import Qz639 Qz11d Qz11c Qzc4 Qz98 Qz9c.
Import GasLimit.
Theorem checked_outer_input {F} input (start s t:state 64 F) scratch p n (limit:word 64) ret:
mapped start ->reached Qz15.entry_call start stateless_decoder_body s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) -> w2n scratch+8<dimword 64 ->
has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n p+w2n n<=w2n limit ->
input_window s p input 0 (w2n n) ->
evaluate(stateless_decoder_body,s)=(Some(panSem.Return ret),t) ->
request_start input=18 /\ exists u,reached Qz15.entry_call start outer_offset_site u /\ evaluate(outer_offset_site,u)=(Some(panSem.Return ret),t) /\
globals u=globals s /\has_word u(strlit "p")(p+n2w 2)%w /\has_word u(strlit "len")(n-n2w 2)%w /\
w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit /\
(forall a,a<>scratch ->a<>(scratch+n2w 8)%w ->memory u a=memory s a).
Proof.
intros M R0 Sc Scratch P Len Room Bytes E0;pose proof(proj1(path_mapped _ _ _ _ M R0)) as C.
destruct(returning_sequence (input_prefix_command 0) (input_prefix_tail 1) s t ret eq_refl E0) as(s1 & H0 & E1).
assert(R1:reached Qz15.entry_call start (input_prefix_tail 1) s1) by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(returning_sequence (input_prefix_command 1) (input_prefix_tail 2) s1 t ret eq_refl E1) as(s2 & H1 & E2).
assert(R2:reached Qz15.entry_call start (input_prefix_tail 2) s2) by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(returning_sequence (input_prefix_command 2) (input_prefix_tail 3) s2 t ret eq_refl E2) as(s3 & H2 & E3).
assert(R3:reached Qz15.entry_call start (input_prefix_tail 3) s3) by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(returning_sequence (input_prefix_command 3) (input_prefix_tail 4) s3 t ret eq_refl E3) as(s4 & H3 & E4).
assert(R4:reached Qz15.entry_call start (input_prefix_tail 4) s4) by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(returning_sequence (input_prefix_command 4) (input_prefix_tail 5) s4 t ret eq_refl E4) as(s5 & H4 & E5).
assert(R5:reached Qz15.entry_call start (input_prefix_tail 5) s5) by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(returning_sequence (input_prefix_command 5) (input_prefix_tail 6) s5 t ret eq_refl E5) as(s6 & H5 & E6).
assert(R6:reached Qz15.entry_call start (input_prefix_tail 6) s6) by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(returning_sequence (input_prefix_command 6) (input_prefix_tail 7) s6 t ret eq_refl E6) as(s7 & H6 & E7).
assert(R7:reached Qz15.entry_call start (input_prefix_tail 7) s7) by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(passed_ssz_guard_state _ _ _ _ C H0) as(G & ->);destruct(passed_ssz_guard_state _ _ _ _ C H1) as(_ & ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))) in G;cbn [eval loc] in G;rewrite Len in G;cbn [ValWord word_cmp] in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64)) with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(assignment_state _ _ _ _ H2) as(v & V & ->);pose proof(increment_eval s(strlit "p")p(n2w 2) P) as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v) in V;rewrite Val in V;injection V as <-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s) in *.
assert(La:has_word a(strlit "len")n) by(apply bind_other;[discriminate|exact Len]).
destruct(assignment_state _ _ _ _ H3) as(v & V & ->);cbn [eval extra.OPT_MMAP] in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v) in V;injection V as <-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a) in *.
destruct(passed_ssz_guard_state b _ _ _ C H4) as(Size & ->).
destruct(store_keeps_bindings _ _ _ _ H5) as(L6 & G6);destruct(store_keeps_bindings _ _ _ _ H6) as(L7 & G7).
assert(Lb:has_word s7(strlit "len")(n-n2w 2)%w) by(unfold has_word;rewrite L7,L6;apply bind_same).
assert(Pb:has_word s7(strlit "p")(p+n2w 2)%w) by(unfold has_word;rewrite L7,L6;apply bind_other;[discriminate|apply bind_same]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit) by(rewrite frame_slot_offset by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64)) with 2;lia).

assert(Nb:has_word b(strlit "len")(n-n2w 2)%w) by apply bind_same.
destruct(cmp_lower_false _ _ _ Size) as(short & fixed & Ns & Fixed & Enough).
change(has_word b(strlit "len")short) in Ns;unfold has_word in Nb,Ns;rewrite Nb in Ns;injection Ns as <-;injection Fixed as <-.
change(w2n(n2w 16:word 64)) with 16 in Enough;rewrite word_sub_w2n in Enough by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64)) with 2 in Enough.
assert(Bp:has_word b(strlit "p")(p+n2w 2)%w) by(unfold b,a;apply bind_other;[discriminate|apply bind_same]).
assert(Read:eval b(offset_expression(strlit "p"))=Some(ValWord(n2w(le32 input 2)))) by
(apply(eval_offset b _ _ input 2 Bp);exact(input_subwindow s p input 0 (w2n n) 2 4 Bytes ltac:(lia))).
destruct(stored_word _ _ _ _ _ _ (Sc:eval b(Var Global(strlit "ssz_offs"))=Some(ValWord scratch)) Read H5) as(_ & First & Miss).
assert(A8:eval s6(offset_destination 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval s6(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn [eval extra.OPT_MMAP];rewrite G6,(Sc:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));(change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity). }
destruct(stored_value _ _ _ _ H6) as(v & V);destruct(op_returns_word _ _ _ _ V) as(w & ->).
destruct(stored_word _ _ _ _ _ _ A8 V H6) as(_ & _ & Other).
destruct(returning_sequence outer_check outer_bindings s7 t ret eq_refl E7) as(u & Check & _).
assert(Args:extra.OPT_MMAP(eval s7)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord(n-n2w 2)%w]) by(cbn [extra.OPT_MMAP eval loc];rewrite G7,G6,(Sc:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch)),Lb;reflexivity).
pose proof(proj1(path_mapped _ _ _ _ M R7)) as C7.
destruct(checked_slice_at_caller s7 u _ scratch (n2w 16) (n-n2w 2)%w 2 (p+n2w 2)%w limit C7 Args ltac:(lia) Check Bound) as(_ & F0 & _).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) outer_check eq_refl s7 u _ C7 Check) as Data.
assert(Ne:scratch<>(scratch+n2w 8)%w) by(intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by exact Scratch;lia).
rewrite(f_equal fst Data:memory u=memory s7),Other,First in F0 by exact Ne.
injection F0 as Eq;rewrite N.mod_small in Eq by(pose proof(le32_bound input 2);change(le32 input 2<18446744073709551616);lia).
split;[unfold request_start;change(16 mod dimword 64) with 16 in Eq;lia|].
exists s7;split;[exact R7|];split;[exact E7|];split;[rewrite G7,G6;reflexivity|];split;[exact Pb|];split;[exact Lb|];split;[exact Bound|].
intros addr Off0 Off8;rewrite Other,Miss by assumption;reflexivity.
Qed.
Theorem stateless_request_offset {F} input (start s t:state 64 F) scratch p n (limit:word 64) ret:
mapped start ->reached Qz15.entry_call start stateless_decoder_body s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) -> w2n scratch+8<dimword 64 ->
has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n p+w2n n<=w2n limit ->
input_window s p input 0 (w2n n) ->
evaluate(stateless_decoder_body,s)=(Some(panSem.Return ret),t) ->
request_start input=18.
Proof. intros M At Sc Space P Len Room Bytes Run;exact(proj1(checked_outer_input input start s t scratch p n limit ret M At Sc Space P Len Room Bytes Run)). Qed.
End Qz63b.

Module Qz63c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz63a Qz63b Qz639 Qz11d.
Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R;[reflexivity|];rewrite <-IHR;destruct H;try reflexivity;
match goal with E:evaluate(_,?st)=(_,?z) |- _=>destruct(evaluate_invariants _ _ _ _ E) as(_ & _ & Endian & _);exact Endian end.
Qed.
Lemma declarations_byte_order {F} ds (s t:state 64 F):evaluate_decls s ds=Some t ->be t=be s.
Proof.
revert s t;induction ds as [|d ds IH];intros s t E;[injection E as <-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;
repeat match type of E with context [match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;
try discriminate E;apply IH in E;exact E.
Qed.
Theorem guest_decoder_bytes input (start s t:state 64 HostMemory) base scratch ret:
mapped start ->reached Qz15.entry_call start (function_body guestFn_decode_host_input) s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((function_body guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
stateless_input_bytes input start t base scratch.
Proof.
intros M R Hp Sc Gap Fit BE Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R) as Ms.
destruct(returning_sequence pre_call host_blob_binding s t ret eq_refl E) as(a & Pre & Tail).
assert(Ra:reached Qz15.entry_call start host_blob_binding a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(host_precheck_input (guestHostMemory input) s a Ms (conj Oracle Host) Pre) as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre) as(_ & Shared & _).
exact(returning_input_bytes input start a t base scratch ret M Ra ltac:(unfold heap_ptr_at;rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Hp) ltac:(rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Sc) Gap Fit (eq_trans(reached_byte_order _ _ _ _ Ra) BE) Align Oa Ha (eq_trans Shared Dom) Tail).
Qed.
Theorem main_decoded_bytes input(start s t:state 64 HostMemory)base scratch:
mapped start ->reached Qz15.entry_call start input_call s ->heap_ptr_at s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n heap_limit ->
be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(input_call,s)=(None,t) ->
stateless_input_bytes input start t base scratch.
Proof.
intros M Site Hp Sc Gap Fit BE Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site)) as C.
unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _) as[[pc [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[exit|]u] eqn:Run;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:Qz1d0.entry_call s (strlit "decode_host_input") [] pc ls sh) by(exists [];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached Qz15.entry_call start pc en) by(eapply reached_child;[exact Site|eapply called_run;exact Entry]) end.
rewrite C in L;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ host_decode_decl L) as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(guest_decoder_bytes input start en u base scratch rv M At Hp Sc Gap Fit BE Al O H Dom Run) as Bytes end.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
exact Bytes.
- destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(ends_path_sound decode_handler);[reflexivity|exact E].
Qed.
Theorem installed_decoder_bytes input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call (set_clock k s0) input_call s ->evaluate(input_call,s)=(None,t) ->
exists base scratch,heap_ptr_at s base /\ stateless_input_bytes input (set_clock k s0) t base scratch.
Proof.
intros D At Run;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(Qz45f.declaration_base _ _ _ D).
destruct(decoder_workspace_reached start s input_call M Base (initial_ssz_offset_literal _ _ D) eq_refl At) as(scratch & Sc & base & Hp & Low & Fit).
destruct(source_decoder_heap start s input_call M Base eq_refl At) as(hp & Ptr & _ & _ & Align).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(reach_first _ _ _ _ At) as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>exact(main_observes_host HostMemory en s M Tail) end. }
assert(O:panSem.ffi s=sourceFfi input) by(exact(eq_trans Ffi(entry_ffi_decls _ _ _ D))).
exists base,scratch;split;[exact Hp|].
exact(main_decoded_bytes input start s t base scratch M At Hp Sc Low Fit (declarations_byte_order _ _ _ D) Align ltac:(rewrite O;reflexivity) ltac:(rewrite O;reflexivity)
(eq_trans(reached_shared_addresses _ _ _ _ At)(entry_shared_decls guestAst _ s0 D)) Run).
Qed.
Theorem installed_request_start input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call(set_clock k s0)input_call s ->evaluate(input_call,s)=(None,t) ->
request_start input=18.
Proof.
intros D At Run;destruct(installed_decoder_bytes input ctxt s0 k s t D At Run)
as(base & scratch & _ & en & last & ret & Visit & Ev & Mem & P & Len & Sc & Hp & Bytes & Low & Room & Cap & Size).
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *.
assert(M:mapped(set_clock k s0)) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
exact(stateless_request_offset input _ en last scratch base (n2w(LENGTH input)) si ret M Visit Sc
ltac:(change(w2n heap_limit) with 2952790016 in Cap;change(dimword 64) with 18446744073709551616;lia) P Len ltac:(unfold guest_input_length in Room;lia) Bytes Ev).
Qed.
Corollary installed_copy_limit input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call(set_clock k s0)input_call s ->evaluate(input_call,s)=(None,t) ->
guest_input_length input<=134217712.
Proof.
intros D At Run;destruct(installed_decoder_bytes input ctxt s0 k s t D At Run)
as(base & scratch & _ & en & last & ret & Visit & Ev & Mem & P & Len & Sc & Hp & Bytes & Low & Room & Cap & Size);exact Size.
Qed.
End Qz63c.

Module Qz63d.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Definition attempt_body:=function_body guestFn_run_attempt.
End Qz63d.

Module Qz63e.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Definition attempt_validation:=match attempt_body with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Lemma attempt_validation_prefix:
attempt_body=Dec(strlit "pl") One(header_load(strlit "si")0)(Seq panLang.Skip attempt_validation).
Proof. reflexivity. Qed.
End Qz63e.

Module Qz63f.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Import Qz63e Qz98.
Definition headers_body:=function_body guestFn_validate_headers.
Definition headers_result_shape:=Comb [One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh") headers_result_shape (strlit "validate_headers")
[header_load(strlit "si")72;header_load(strlit "si")80] headers_after.
Proof. reflexivity. Qed.
Lemma returning_header_count {F}(s t:state 64 F) ret:
evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->
exists n,has_word s(strlit "n")n /\w2n n<=256.
Proof.
intro E;destruct(after_raise_guard _ _ _ _ _ _ _ E) as(Test & _).
destruct(cmp_lower_false _ _ _ Test) as(x & n & X & N & Le).
cbn [eval] in X;injection X as <-;exists n;split;[exact N|exact Le].
Qed.
Lemma headers_source_lookup (arr n:word 64) pc ls rt:
lookup_code guest_table(strlit "validate_headers")[ValWord arr;ValWord n]=Some(pc,(ls,rt)) ->
pc=headers_body /\ls=(FEMPTY |+ (strlit "arr",ValWord arr) |+ (strlit "n",ValWord n)) /\rt=headers_result_shape.
Proof.
unfold lookup_code;assert(H:FLOOKUP guest_table(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,headers_result_shape))) by(vm_compute;reflexivity).
rewrite H;destruct(_ && _)%bool;[intros E;injection E as <- <- <-;repeat split;reflexivity|discriminate].
Qed.
End Qz63f.

Module Qz640.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1df Qzc0 Qz9c Qz96 Qz9d Qzd Qzb Qz1e.
Open Scope N_scope.

(** Only the start of a store needs checking. Each additional word of a
    successful aggregate store stays above that start in ordinary memory. *)
Fixpoint stores_at_offsets (key:mlstring) (limit:N) (p:prog 64) : bool :=
match p with
| Seq (Store addr _) tail =>
match fixed_offset key addr with
| Some off => (off <=? limit) && stores_at_offsets key limit tail
| None => false end
| panLang.Return _ => true
| _ => false end.

Theorem stores_at_offsets_preserve_below {F} key limit p :
stores_at_offsets key limit p=true -> forall (s t:state 64 F) base r,
mapped s -> has_word s key base -> w2n base+limit<dimword 64 ->
evaluate(p,s)=(r,t) -> forall a,w2n a<w2n base ->memory t a=memory s a.
Proof.
induction p;intros Q st t base r M K Room E a Low;try discriminate Q.
- destruct p1;try discriminate Q;cbn [stores_at_offsets] in Q.
destruct (fixed_offset key e) as [off|] eqn:Addr;[|discriminate Q].
apply andb_true_iff in Q as (Le & Tail);apply N.leb_le in Le.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(Store e e0,st)) as [res u] eqn:Store.
assert(Frame:locals u=locals st /\ memory u a=memory st a).
{ rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store.
rewrite(fixed_address _ _ _ _ _ Addr K) in Store.
destruct(eval st e0);[|injection Store as <- <-;auto].
cbn [ValWord] in Store;rewrite(proj2 M) in Store;destruct(mem_stores _ _ _ _) as [m|] eqn:W;
[|injection Store as <- <-;auto].
injection Store as <- <-;split;[reflexivity|].
assert(B:w2n base<=w2n(base+n2w off)%w) by (rewrite frame_slot_offset by lia;lia).
exact(stores_above _ _ _ _ _ B W a Low).
}
destruct Frame as (Loc & Mem);destruct res;[injection E as <- <-;exact Mem|].
rewrite (IHp2 Tail u t base r (mapped_preserved _ _ _ _ Store M) ltac:(unfold has_word;rewrite Loc;exact K) Room E a Low);exact Mem.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;reflexivity.
Qed.
Definition point_initialiser p:=p=function_body guestFn_ec_set_infinity \/ p=function_body guestFn_ec_set_affine.
Corollary point_initialiser_frame {F} p (s t:state 64 F) pt r:
point_initialiser p -> mapped s -> has_word s(strlit "pt")pt ->w2n pt+96<=dimword 64 ->
evaluate(p,s)=(r,t) ->forall a,w2n a<w2n pt ->memory t a=memory s a.
Proof.
intros Init M P Room;apply(stores_at_offsets_preserve_below (strlit "pt") 64 p);try assumption;[destruct Init as [->| ->];reflexivity|lia].
Qed.
End Qz640.

Module Qz641.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Import Qz63f Qzb0 Qz1a0.
Import Qz1df Qzc0 Qz9c Qza1 Qz505 Qz8e Qz1e Qz9d Qz640.
Definition record_below key size p:=forall F(s t:state 64 F) r (base a:word 64),
mapped s ->has_word s key base ->w2n base+size<=dimword 64 ->w2n a<w2n base ->
evaluate(p,s)=(r,t) ->memory t a=memory s a /\globals t=globals s.
Lemma record_reader key size p:arithmetic_read_only(arithmetic_reader 8)p=true ->record_below key size p.
Proof.
intros Q F s t r base a M H Fit Low E.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) p Q s t r (proj1 M) E) as D.
unfold memory_globals in D;injection D as Mem G;rewrite Mem;auto.
Qed.
Lemma record_store key size addr e off:fixed_offset key addr=Some off ->off<size ->record_below key size(panLang.Store addr e).
Proof.
intros A O F s t r base a M K Fit Low E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite(fixed_address _ _ _ _ _ A K) in E.
destruct(eval s e);[|injection E as <- <-;auto];cbn [ValWord] in E;rewrite(proj2 M) in E.
destruct(mem_stores _ _ _ _) eqn:W;[|injection E as <- <-;auto].
injection E as <- <-;split;[|reflexivity];eapply stores_above;[|exact W|exact Low];rewrite frame_slot_offset by lia;lia.
Qed.
End Qz641.

Module Qz642.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Import Qz63f Qzb0 Qz1a0.
Import Qz1df Qzc0 Qz9c Qza1 Qz505 Qz8e Qz1e Qz9d Qz640.
Import Qz641 Qz1d4 Qz3ce.
Import Qzc8 Qzaf Qzc7 Qza2.
Ltac header_field_program callee:=
first [apply frame_read;apply(arithmetic_read_only_sound _ (arithmetic_reader_sound 5));vm_compute;reflexivity
|apply frame_bind_read;[first[exact callee|apply frame_read_call;apply(arithmetic_reader_sound 5);vm_compute;reflexivity]|header_field_program callee]
|apply frame_seq;header_field_program callee|apply frame_if;header_field_program callee
|apply frame_dec;header_field_program callee|apply frame_while;header_field_program callee].
Lemma hdr_uint_field_frame {F}:@frame_call F(strlit "hdr_uint_field").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (function_body guestFn_hdr_uint_field) (Comb[One;One]));[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_hdr_uint_field body];header_field_program (@item_framed F).
Qed.
Lemma hdr_bytes_field_frame {F}:@frame_call F(strlit "hdr_bytes_field").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (function_body guestFn_hdr_bytes_field) (One));[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_hdr_bytes_field body];header_field_program (@item_framed F).
Qed.
Lemma hdr_raw_field_frame {F}:@frame_call F(strlit "hdr_raw_field").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One)] (function_body guestFn_hdr_raw_field) (Comb[One;One]));[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_hdr_raw_field body];header_field_program (@item_framed F).
Qed.
Lemma hdr_word_field_frame {F}:@frame_call F(strlit "hdr_word_field").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One)] (function_body guestFn_hdr_word_field) (One));[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_hdr_word_field body];header_field_program (@hdr_uint_field_frame F).
Qed.
Lemma hdr_u256_field_frame {F}:@frame_call F(strlit "hdr_u256_field").
Proof.
apply(frame_entry _ [(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (function_body guestFn_hdr_u256_field) (Comb[One;One;One;One]));[vm_compute;reflexivity|].
unfold function_body;cbn [guestFn_hdr_u256_field body];header_field_program (@hdr_uint_field_frame F).
Qed.
End Qz642.

Module Qz643.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Import Qz63f Qzb0 Qz1a0.
Import Qz1df Qzc0 Qz9c Qza1 Qz505 Qz8e Qz1e Qz9d Qz640.
Import Qz641 Qz1d4 Qz3ce.
Import Qzc8 Qzaf Qzc7 Qza2.
Import Qz642 Qzc1 Qzbc.
Definition arena_record_frame key size p:=forall F(s t:state 64 F) r (base hp fp sp a:word 64),
mapped s ->has_word s key base ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n base+size<=w2n hp ->w2n a<w2n base ->evaluate(p,s)=(r,t) ->successful r ->
arena_pointers t hp fp sp /\memory t a=memory s a.
Lemma arena_record_pure key size p:record_below key size p ->arena_record_frame key size p.
Proof.
intros Keep F s t r base hp fp sp a M K Ptr O Room Low E Ok.
destruct(Keep F s t r base a M K ltac:(pose proof(w2n_lt hp);lia) Low E) as(Mem & Gl).
split;[unfold arena_pointers;rewrite Gl;exact Ptr|exact Mem].
Qed.
Lemma lifted_header_call {F} f (vs:list(panSem.v 64)) pc ls rt (s t:state 64 F) ret hp fp sp:
@frame_call F f ->lookup_code guest_table f vs=Some(pc,(ls,rt)) ->mapped s ->arena_pointers s hp fp sp ->
ordered_arenas hp fp sp ->evaluate(pc,s)=(Some(panSem.Return ret),t) ->
arena_pointers t hp fp sp /\forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Cal L M P O E;assert(Pre:Qzc8.framed s s hp fp sp) by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Cal vs pc ls rt L s s t hp fp sp ret Pre E) as(_ & _ & Pt & (_ & _ & Below) & _).
split;[exact Pt|];intros a Low;apply Below;destruct O as(_ & B & B' & _);lia.
Qed.
Lemma arena_record_assigned key size dst f args:(forall F,@frame_call F f) ->
arena_record_frame key size(panLang.Call(Some(Some(Local,dst),None)) f args).
Proof.
intros Cal F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|injection E as <- <-;contradiction];rewrite(proj1 M) in E.
destruct(lookup_code _ _ _) as[[pc [ls rt]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[res|] z] eqn:C;[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(negb _) eqn:Sh;[injection E as <- <-;contradiction|];destruct(is_valid_value _ _ _ _);injection E as <- <-;try contradiction.
lazymatch type of C with evaluate(_,?en)=_=>destruct(lifted_header_call _ _ _ _ _ en z _ hp fp sp (Cal F) L M P O C) as(Pt & Below) end.
split;[exact Pt|apply Below;lia].
Qed.
Lemma arena_record_bind key size dst sh f args q:dst<>key ->(forall F,@frame_call F f) ->arena_record_frame key size q ->
arena_record_frame key size(DecCall dst sh f args q).
Proof.
intros Ne Cal Rest F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|];[|injection E as <- <-;contradiction];rewrite(proj1 M) in E.
destruct(lookup_code _ _ _) as[[pc [ls rt]]|] eqn:L;[|injection E as <- <-;contradiction].
destruct(clock s=?0);[injection E as <- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[res|] z] eqn:C;[destruct res|];try solve[injection E as <- <-;contradiction].
destruct(_ && _)%bool;[|injection E as <- <-;contradiction];destruct(evaluate(q,_)) as[o last] eqn:Body;injection E as <- <-.
lazymatch type of C with evaluate(_,?en)=_=>destruct(lifted_header_call _ _ _ _ _ en z _ hp fp sp (Cal F) L M P O C) as(Pz & Below);pose proof(mapped_preserved _ en _ _ C M) as Mz end.
lazymatch type of Body with evaluate(_,?b)=_=>destruct(Rest F b last o base hp fp sp a Mz (bind_other _ _ _ _ _ Ne K) Pz O Room Low Body Ok) as(Pl & Mem) end.
split;[exact Pl|exact(eq_trans Mem (Below a ltac:(lia)))].
Qed.
Lemma arena_record_seq key size x y:Qz8e.framed key x=true ->arena_record_frame key size x ->arena_record_frame key size y ->
arena_record_frame key size(Seq x y).
Proof.
intros Frame X Y F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(x,s)) as[o z] eqn:A;destruct o;[injection E as <- <-;exact(X _ _ _ _ _ _ _ _ _ M K P O Room Low A Ok)|].
destruct(X _ _ _ _ _ _ _ _ _ M K P O Room Low A Logic.I) as(Pz & Mem).
assert(Kz:has_word z key base) by(unfold has_word;rewrite(Qz8e.framed_sound _ _ Frame _ _ _ A Logic.I);exact K).
destruct(Y _ _ _ _ _ _ _ _ _ (mapped_preserved _ _ _ _ A M) Kz Pz O Room Low E Ok) as(Pt & End);split;[exact Pt|exact(eq_trans End Mem)].
Qed.
Lemma arena_record_if key size g x y:arena_record_frame key size x ->arena_record_frame key size y ->arena_record_frame key size(If g x y).
Proof.
intros X Y F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as[[[w]| |]|];try solve[injection E as <- <-;contradiction].
destruct(negb _);[eapply X|eapply Y];eassumption.
Qed.
End Qz643.

Module Qz644.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Import Qz63f Qzb0 Qz1a0.
Import Qz1df Qzc0 Qz9c Qza1 Qz505 Qz8e Qz1e Qz9d Qz640.
Import Qz641 Qz1d4 Qz3ce.
Import Qzc8 Qzaf Qzc7 Qza2.
Import Qz642 Qzc1 Qzbc.
Import Qz643.
Fixpoint arena_record_check key size (allow:mlstring->bool)(p:prog 64):=match p with
|panLang.Store a _=>match fixed_offset key a with Some off=>off<?size|None=>false end
|Seq x y=>Qz8e.framed key x && arena_record_check key size allow x && arena_record_check key size allow y
|If _ x y=>arena_record_check key size allow x && arena_record_check key size allow y
|DecCall k _ f _ q=>bool_decide(k<>key) && allow f && arena_record_check key size allow q
|panLang.Call(Some(Some(Local,_),None)) f _=>allow f
|_=>arithmetic_read_only(arithmetic_reader 8)p end.
Theorem arena_record_check_sound key size allow:
(forall f,allow f=true ->forall F,@frame_call F f) ->forall p,arena_record_check key size allow p=true ->arena_record_frame key size p.
Proof.
intros Env p;induction p;cbn [arena_record_check];intro Q;try solve[apply arena_record_pure,record_reader;exact Q].
- destruct(fixed_offset key e) as[off|] eqn:A;[|discriminate Q];apply arena_record_pure;apply(record_store _ _ _ _ off A),N.ltb_lt,Q.
- apply andb_true_iff in Q as(Both & R);apply andb_true_iff in Both as(Frame & L);apply arena_record_seq;auto.
- apply andb_true_iff in Q as(L & R);apply arena_record_if;auto.
- destruct o as[[[[kind dst]|][h|]]|];try destruct kind;try solve[apply arena_record_pure,record_reader;exact Q].
apply arena_record_assigned,Env,Q.
- apply andb_true_iff in Q as(Both & Body);apply andb_true_iff in Both as(Ne & Read);apply bool_decide_spec in Ne;apply arena_record_bind;auto.
Qed.
Definition header_field_reader(f:mlstring):=bool_decide(f=strlit "hdr_uint_field" \/f=strlit "hdr_bytes_field" \/ f=strlit "hdr_raw_field" \/f=strlit "hdr_word_field" \/f=strlit "hdr_u256_field").
Lemma header_field_reader_valid f:header_field_reader f=true ->forall F,@frame_call F f.
Proof.
unfold header_field_reader;intro Q;apply bool_decide_spec in Q;destruct Q as[->|[->|[->|[->| ->]]]];intro F;
first[apply hdr_uint_field_frame|apply hdr_bytes_field_frame|apply hdr_raw_field_frame|apply hdr_word_field_frame|apply hdr_u256_field_frame].
Qed.
Definition decoded_header_binding:=match find_binding(strlit "h")(function_body guestFn_decode_header) with Some q=>q|_=>panLang.Skip end.
Definition decoded_header_fields:=binding_continuation decoded_header_binding.
Example actual_header_fields:
decoded_header_binding=DecCall(strlit "h") One(strlit "alloc")[panLang.Const(n2w 248)]decoded_header_fields /\
arena_record_check(strlit "h")248 header_field_reader decoded_header_fields=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem decoded_header_fields_frame:arena_record_frame(strlit "h")248 decoded_header_fields.
Proof. apply(arena_record_check_sound _ _ _ header_field_reader_valid), (proj2 actual_header_fields). Qed.
End Qz644.

Module Qz645.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Import Qz63f Qz1a0.
Import Qz1df Qzc0 Qz9c Qza1 Qz505 Qz8e Qz1e Qz9d Qz640.
Import Qz641 Qz1d4 Qz3ce.
Import Qzc8 Qzc7 Qza2.
Import Qz642 Qzc1 Qzbc.
Import Qz643.
Import Qz644 Qzd7 Qz3c2 Qze3 Qz2c1 Qz99 Qz171 Qzb8 Qzaf Qzb0.
Import Parameters.
Definition header_grows p:=forall F(s t:state 64 F) hp fp sp ret,
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists hp',w2n hp<=w2n hp' /\arena_pointers t hp' fp sp /\ordered_arenas hp' fp sp /\
forall a,w2n a<w2n hp ->memory t a=memory s a.
Lemma decoded_header_alloc_grows:header_grows decoded_header_binding.
Proof.
intros F s t hp fp sp ret M P O E;rewrite(proj1 actual_header_fields) in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & A & L & Call & Body & ->).
injection A as <-;rewrite(proj1 M) in L.
destruct(alloc_array_call (n2w 248) pc ls rt (dec_clock s) z hp fp sp val (proj1 M) P O L Call) as(-> & Room & Ptr & Ord & Mem).
set(hp':=heap_next hp(n2w 248)) in *;change(w2n hp+248<=w2n hp') in Room.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(mapped_preserved _ en _ _ Call M) as Mz end.
lazymatch type of Body with evaluate(_,?b)=_=>pose proof(fun a Low=>decoded_header_fields_frame F b last _ hp hp' fp sp a Mz (bind_same _ _ _) Ptr Ord Room Low Body Logic.I) as Keep end.
assert(Pos:0<w2n hp) by(destruct O as(H & _);change(2701131776<=w2n hp) in H;lia).
exists hp';split;[lia|];split;[exact(proj1(Keep (n2w 0) ltac:(change(0<w2n hp);lia)))|];split;[exact Ord|].
intros a Low;exact(eq_trans(proj2(Keep a Low))(f_equal(fun m=>m a) Mem)).
Qed.
Lemma header_grows_decl k sh e q:header_grows q ->header_grows(Dec k sh e q).
Proof.
intros Q F s t hp fp sp r M P O E;destruct(returned_decl _ _ _ _ _ _ _ E) as(v & u & _ & Body & ->).
exact(Q F (set_var k v s) u hp fp sp r M P O Body).
Qed.
Lemma header_grows_guard g q:ordinary_or_raise g=true ->arithmetic_read_only(arithmetic_reader 5)g=true ->
header_grows q ->header_grows(Seq g q).
Proof.
intros Fall Read Q F s t hp fp sp r M P O E;destruct(seq_return_after _ _ _ _ _ (fun a b v R=>ordinary_or_raise_sound g Fall a b _ R) E) as(u & Guard & Body).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ Read _ _ _ (proj1 M) Guard) as Eq.
unfold memory_globals in Eq;injection Eq as Mu Gu.
assert(Pu:arena_pointers u hp fp sp) by(unfold arena_pointers;rewrite Gu;exact P).
destruct(Q F u t hp fp sp r (mapped_preserved _ _ _ _ Guard M) Pu O Body) as(h & L & Pt & Ot & Frame).
exists h;split;[exact L|];split;[exact Pt|];split;[exact Ot|];intros a B;rewrite Frame,Mu by assumption;reflexivity.
Qed.
End Qz645.

Module Qz646.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz344 Qz3c6 Qz96 Qzd Qzf Qzb.
Open Scope N_scope.
Definition keccak_lane_offsets:=List.map (fun i=>8*N.of_nat i) (List.seq 0 25).
Example permutation_stores_checked:
writes_local_slots (strlit "stp") keccak_lane_offsets (function_body guestFn_keccak_f1600)=true.
Proof. vm_compute;reflexivity. Qed.
Definition keccak_lanes (ptr:word 64):footprint:=fun a=>exists off,In off keccak_lane_offsets /\a=(ptr+n2w off)%w.
Theorem permutation_frame {F} (s t:state 64 F) ptr ret:
has_word s(strlit "stp")ptr ->evaluate(function_body guestFn_keccak_f1600,s)=(Some(panSem.Return ret),t) ->
forall frame,disjoint_cells(cells frame)(keccak_lanes ptr) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros P E frame D;apply(heap_frame frame (keccak_lanes ptr) (memory s) (memory t));[|exact D].
intros a Out;eapply(proj2(local_slots_sound _ _ _ permutation_stores_checked s t _ ptr a P _ (or_intror(ex_intro _ _ eq_refl)) E)).
Unshelve. intros off I Eq;apply Out;exists off;auto.
Qed.

Import Qz7b Qz22 Qz11 Qz8e Qzc4 Qz9c Qz9d Qzd6 Qzbf Qz8a Qzb1 Qz99 Qzd9 Qz171 Qz2c1 Qz1d1 Qz1e.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz420 Qz7c Qzc7 Qz343 Qz10.
Import Qz421.
Lemma word_sponge_guard {F} (s:state 64 F) n i:
has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->i<=n ->n<dimword 64 ->
eval s (fst(fst hash_parts))=Some(ValWord(if (i+136) mod dimword 64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;change(eval s(Cmp NotLower (local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if (i+136) mod dimword 64<=?n then n2w 1 else n2w 0))).
cbn [eval];rewrite(increment_eval _ _ _ _ I),N,word_add_n2w;cbn [word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,(N.mod_small n _ Fit).
destruct(N.ltb_spec n ((i+136) mod dimword 64)),(N.leb_spec ((i+136) mod dimword 64)n);try lia;reflexivity.
Qed.

Theorem word_sponge_frame {F} (s t:state 64 F) base n i:
code s=guest_table ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w i) ->
has_word s(strlit "stp")base ->i<=n ->n<dimword 64 ->evaluate(full_block_loop,s)=(None,t) ->
exists end_,
has_word t(strlit "i")(n2w end_) /\end_<=n /\n-end_<136 /\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\
forall frame,disjoint_cells(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
remember(clock s) as remaining eqn:Rank;revert s t i Rank.
induction remaining as [remaining IH] using (well_founded_induction N.lt_wf_0).
intros s t i -> C Nw I B Le Fit E;unfold full_block_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(word_sponge_guard s n i Nw I Le Fit) in E;destruct(N.leb_spec((i+136) mod dimword 64)n) as [More|Done].
2:{ injection E as <-;exists i;pose proof(N.mod_le (i+136)(dimword 64) ltac:(discriminate));split;[exact I|split;[exact Le|split;[lia|auto]]]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(clock s=?0) eqn:Cl;[discriminate E|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s)) as [[r|] u] eqn:Body.
{ pose proof(ordinary_or_raise_sound hash_step eq_refl _ _ _ Body) as Flow;destruct r;contradiction || discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";hash_ptr])
(Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u)) in Body.
destruct(seq_done _ _ _ _ Body) as (v & Call & Next).
pose proof(discard_call_locals _ _ _ _ Call) as Lv.
assert(Iv:has_word v(strlit "i")(n2w i)) by (unfold has_word;rewrite Lv;exact I).
destruct(assignment_state _ _ _ _ Next) as (w & V & ->);rewrite(increment_eval _ _ _ _ Iv),word_add_n2w in V;injection V as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136))) v) in *.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence ||reflexivity. }
assert(Inext:has_word next(strlit "i")(n2w(i+136))) by (unfold next,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(evaluate_clock _ _ _ _ Body) as Fuel;change(clock next<=clock s-1) in Fuel.
set(j:=(i+136) mod dimword 64) in *.
assert(J:has_word next(strlit "i")(n2w j)) by(unfold j;rewrite <- (@w2n_n2w 64 (i+136)),n2w_w2n;exact Inext).
destruct(IH (clock next) ltac:(lia) next t j eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Body) C)
ltac:(unfold has_word;rewrite Names by discriminate;exact Nw) J
ltac:(unfold has_word;rewrite Names by discriminate;exact B) More Fit E) as (k & Id & Bound & Small & Later & Keep).
exists k.
split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(sponge_call_frame (dec_clock s) v (local_arg "stp") hash_ptr base C B Call frame D Own).
Qed.
End Qz646.

Module Qz647.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz344 Qz3c6 Qz96 Qzd Qzf Qzb.
Open Scope N_scope.
Import Qz7b Qz22 Qz11 Qz8e Qzc4 Qz9c Qz9d Qzd6 Qzbf Qz8a Qzb1 Qz99 Qzd9 Qz171 Qz2c1 Qz1d1 Qz1e.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz420 Qz7c Qzc7 Qz343 Qz10.
Import Qz421 Qz13b Qzd5 Qz1df Qz2c0.
Import Qz422 Qz2bb Qz2bd Qz2bc ProtectedGlobal Qz258 Qzd4 Qzc4 Qz9d Qz96.
Import alignment.
Import Qz424 Qzb0.
Import Qz425 Qzf.
Import Qz426 Qz646.
Lemma word_indexed_hash_frame {F} (s t:state 64 F) st pad out n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "stp")st ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_index_scope,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & last & [= <-] & Body & ->).
set(entry:=set_var (strlit "i")(ValWord(n2w 0)) s) in *.
destruct(seq_return_after full_block_loop remainder_body entry last ret (fun a b v R=>ordinary_or_raise_sound full_block_loop eq_refl a b _ R) Body) as (u & Loop & Tail).
assert(S:has_word entry(strlit "stp")st) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:has_word entry(strlit "n")(n2w n)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:has_word entry(strlit "i")(n2w 0)) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(word_sponge_frame entry u st n 0 C Ns Z S ltac:(lia) Fit Loop) as (blocks & Idx & Le & Small & Other & W).
pose proof(full_globals_sound (strlit "keccak_pad") _ (@preserves_key_sound F _ 6) full_block_loop eq_refl entry u None C Loop) as Gu.
refine(hash_remainder_frame u last st pad out n _ ret (eq_trans(evaluate_code_invariant _ _ _ _ Loop) C) (eq_trans Gu Pad) _ _ _ Idx Le ltac:(lia) Small Al Rs Rp Ro Tail frame P _).
- unfold has_word;rewrite Other by discriminate;exact S.
- unfold has_word;rewrite Other by discriminate;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold has_word;rewrite Other by discriminate;exact Ns.
- exact(W frame (lane_separation frame st Rs (proj1 P)) Own).
Qed.
Theorem word_keccak256_preserves_frame {F} (s t:state 64 F) st pad out n ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<dimword 64 ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(hash_body,s)=(Some(panSem.Return ret),t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change hash_body with (Dec (strlit "stp") One (Var Global (strlit "keccak_st")) (Seq keccak_state_clear hash_index_scope)) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (value & last & V & Body & ->).
cbn [eval] in V;rewrite St in V;injection V as <-.
set(entry:=set_var(strlit "stp")(ValWord st)s) in *.
destruct(returning_sequence keccak_state_clear _ entry last ret eq_refl Body) as (u & Clear & Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st)) by (unfold entry;cbn [eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_call_range entry u (local_arg "stp") 200 st C S eq_refl eq_refl As Rs Clear) as (Gu & W).
pose proof(discard_call_locals _ _ _ _ Clear) as Lu.
refine(word_indexed_hash_frame u last st pad out n ret (eq_trans(evaluate_code_invariant _ _ _ _ Clear) C) _ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold has_word;rewrite Lu;exact S.
- unfold has_word;rewrite Lu;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold has_word;rewrite Lu;unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(frame_byte_range entry u _ _ W frame (proj1 P) Own).
Qed.
End Qz647.

Module Qz648.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz344 Qz3c6 Qz96 Qzd Qzf Qzb.
Open Scope N_scope.
Import Qz7b Qz22 Qz11 Qz8e Qzc4 Qz9c Qz9d Qzd6 Qzbf Qz8a Qzb1 Qz99 Qzd9 Qz171 Qz2c1 Qz1d1 Qz1e.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qz420 Qz7c Qzc7 Qz343 Qz10.
Import Qz421 Qz13b Qzd5 Qz1df Qz2c0.
Import Qz422 Qz2bb Qz2bd Qz2bc ProtectedGlobal Qz258 Qzd4 Qzc4 Qz9d Qz96.
Import alignment.
Import Qz424 Qzb0.
Import Qz425 Qzf.
Import Qz426 Qz427 Qz3da Qz1ee Qz3d4 Qz1e2 Qz3d7 Qz3d8 Qz3c6 Qz9b Qzd7 Qz1b8.
Import Qz647.
Lemma word_keccak_call_frame {F} (s t:state 64 F) src len dst st pad out (n:word 64):
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->
w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->
forall frame,hash_permissions frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw As Ap Rs Rp Ro E frame P Own.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & mid & Args & L & R & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite Out,Nw in Args;destruct(eval s src) as [v|];[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(word_keccak256_preserves_frame entry mid st pad out (w2n n) rv C St Pad _ _ (w2n_lt n) As Ap Rs Rp Ro R frame P Own) end.
all:rewrite ?n2w_w2n;unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma keccak_preserves_low_cell {F} (s t:state 64 F) src len dst st pad out n a:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n out ->w2n out+32<=dimword 64 ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap Rs Rp Ro Fit E.
apply(word_keccak_call_frame s t src len dst st pad out n C St Pad D L As Ap ltac:(lia) ltac:(lia) Fit E (word_points_to a(memory s a))).
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End Qz648.

Module Qz649.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Import Qz63f Qz1a0.
Import Qz1df Qzc0 Qz9c Qza1 Qz505 Qz8e Qz1e Qz9d Qz640.
Import Qz641 Qz1d4 Qz3ce.
Import Qzc8 Qzc7 Qza2.
Import Qz642 Qzc1 Qzbc.
Import Qz643.
Import Qz644 Qzd7 Qz3c2 Qze3 Qz2c1 Qz99 Qzb8 Qzaf Qzb0.
Import Parameters.
Import Qz645 Qz96 Qz1e2.
Definition grows_call f:=forall (vs:list(panSem.v 64)) pc ls rt,lookup_code guest_table f vs=Some(pc,(ls,rt)) ->header_grows pc.
Lemma scratch_call_grows f:(forall F,@frame_call F f) ->grows_call f.
Proof.
intros Fr vs pc ls rt L F s t hp fp sp ret M P O E.
destruct(lifted_header_call _ _ _ _ _ s t ret hp fp sp (Fr F) L M P O E) as(Pt & Mem).
exists hp;split;[lia|auto].
Qed.
Lemma slices_call_grows:grows_call(strlit "rlp_list_to_slices").
Proof.
intros vs pc ls rt L F s t hp fp sp ret M P O E.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite <-(proj1 M) in L;pose proof(mapped_body s _ _ _ _ _ pc ls rt (proj1 M) Fn L) as BP;rewrite BP in E.
destruct(bounded_slices_frame _ _ _ _ _ _ M P O E) as(n & _ & _ & Room & Pt & Ot & (_ & _ & Low) & _).
eexists;split;[|split;[exact Pt|auto]];eapply N.le_trans;[|exact Room];lia.
Qed.
Lemma header_grows_bind k sh f args q:grows_call f ->header_grows q ->header_grows(DecCall k sh f args q).
Proof.
intros Fn Q F s t hp fp sp ret M P O E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & mid & last & A & L & Run & Body & ->).
rewrite(proj1 M) in L.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Fn vs pc ls rt L F en mid hp fp sp val M P O Run) as(h & Room & Ph & Oh & Below);
pose proof(mapped_preserved _ en _ _ Run M) as Mm end.
lazymatch type of Body with evaluate(_,?b)=_=>destruct(Q F b last h fp sp ret Mm Ph Oh Body) as(fin & Space & Pt & Ot & Saved) end.
exists fin;split;[lia|];split;[exact Pt|];split;[exact Ot|].
intros a Low;exact(eq_trans(Saved a ltac:(lia))(Below a Low)).
Qed.
Theorem decoded_header_preserves_lower_memory:header_grows(function_body guestFn_decode_header).
Proof.
apply header_grows_bind;[apply scratch_call_grows;intro;apply full_framed|].
apply header_grows_guard;[reflexivity|vm_compute;reflexivity|].
apply header_grows_bind;[exact slices_call_grows|].
do 3 apply header_grows_decl.
apply header_grows_guard;[reflexivity|vm_compute;reflexivity|exact decoded_header_alloc_grows].
Qed.
End Qz649.

Module Qz64a.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Import Qz63f Qzb0 Qz9d Qz1a0 Qza1.
Definition header_area_size(stride:N):exp 64:=Op Add[Panop Mul[loc "n";panLang.Const(n2w stride)];panLang.Const(n2w stride)].
Lemma header_area_bytes {F}(s:state 64 F)n stride:
has_word s(strlit "n")(n2w n) ->
eval s(header_area_size stride)=Some(ValWord(n2w(n*stride+stride))).
Proof.
intro N;cbn [header_area_size loc eval extra.OPT_MMAP];rewrite N.
change(Some(ValWord(((n2w n*n2w stride)+(n2w stride+n2w 0))%w:word 64))=Some(ValWord(n2w(n*stride+stride)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma allocate_header_area {F}(s t:state 64 F) key q n stride hp ret:
code s=guest_table ->has_word s(strlit "n")(n2w n) ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
n*stride+stride<dimword 64 ->
evaluate(DecCall key One(strlit "alloc")[header_area_size stride]q,s)=(Some(panSem.Return ret),t) ->
let next:=heap_next hp(n2w(n*stride+stride)) in
exists (b last:state 64 F),evaluate(q,b)=(Some(panSem.Return ret),last) /\
code b=guest_table /\memaddrs b=memaddrs s /\memory b=memory s /\globals b=globals s |+ (strlit "heap_ptr",ValWord next) /\
has_word b key hp /\(forall k w,k<>key ->has_word s k w ->has_word b k w) /\
w2n hp+(n*stride+stride)<=w2n next /\w2n next<=w2n heap_limit /\memory_globals t=memory_globals last.
Proof.
intros C N H Fit Size E next.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & mid & last & Args & L & Call & Body & ->).
cbn [extra.OPT_MMAP] in Args;rewrite(header_area_bytes _ _ _ N) in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en mid _ val C eq_refl Call) as(h & Ptr & Room & Cap & -> & Mem & Gl) end.
change(heap_ptr_at s h) in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Size.
lazymatch type of Body with evaluate(_,?b)=_=>exists b,last end.
split;[exact Body|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call) C)|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Call))|];split;[exact Mem|];split;[exact Gl|];split;[apply bind_same|].
split;[intros k w Ne Hw;apply bind_other;[congruence|exact Hw]|].
auto.
Qed.
Definition header_loop_setup:=match headers_body with Seq _ (DecCall _ _ _ _ (DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Theorem allocated_header_arrays {F}(s t:state 64 F) (n hp:word 64) ret:
code s=guest_table ->has_word s(strlit "n")n ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->
let count:=w2n n in let hashes:=heap_next hp(n2w(count*8+8)) in let end_:=heap_next hashes(n2w(count*32+32)) in
exists (b last:state 64 F),evaluate(header_loop_setup,b)=(Some(panSem.Return ret),last) /\memory b=memory s /\
has_word b(strlit "hs")hp /\has_word b(strlit "hashes")hashes /\has_word b(strlit "n")n /\
heap_ptr_at b end_ /\count<=256 /\w2n hp+count*8+8<=w2n hashes /\w2n hashes+count*32+32<=w2n end_ /\
w2n end_<=w2n heap_limit /\code b=guest_table /\memaddrs b=memaddrs s /\
globals b=(globals s |+ (strlit "heap_ptr",ValWord hashes)) |+ (strlit "heap_ptr",ValWord end_) /\memory_globals t=memory_globals last.
Proof.
intros C N H Fit E count hashes end_.
destruct(returning_header_count _ _ _ E) as(v & V & Cap).
unfold has_word in V;rewrite N in V;injection V as <-.
destruct(after_raise_guard _ _ _ _ _ _ _ E) as(_ & Body).
assert(Nc:has_word s(strlit "n")(n2w count)) by(unfold count;rewrite n2w_w2n;exact N).
assert(Sz:count*8+8<dimword 64 /\count*32+32<dimword 64) by(unfold count;change(dimword 64) with 18446744073709551616;lia).
destruct(allocate_header_area s t (strlit "hs") _ count 8 hp ret C Nc H Fit (proj1 Sz) Body)
as(a & z & Tail & Ca & Da & Ma & Ga & Ha & Ka & Ra & Ba & Mz).
assert(Ptr:heap_ptr_at a hashes) by(unfold heap_ptr_at;rewrite Ga,FLOOKUP_UPDATE;reflexivity).
destruct(allocate_header_area a z (strlit "hashes") header_loop_setup count 32 hashes ret Ca (Ka (strlit "n") (n2w count) ltac:(discriminate) Nc) Ptr Ba (proj2 Sz) Tail)
as(b & last & Run & Cb & Db & Mb & Gb & Hb & Kb & Rb & Bb & Ml).
exists b,last;split;[exact Run|];split;[exact(eq_trans Mb Ma)|];split;[apply Kb;[discriminate|exact Ha]|].
split;[exact Hb|];split;[apply Kb;[discriminate|apply Ka;[discriminate|exact N]]|].
split;[unfold heap_ptr_at;rewrite Gb,FLOOKUP_UPDATE;reflexivity|].
fold hashes in Ra;fold end_ in Rb,Bb;fold hashes in Ga;fold end_ in Gb;repeat split;try lia;try assumption;congruence.
Qed.
End Qz64a.

Module Qz64b.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Import Qz63f Qz1a0.
Import Qz1df Qzc0 Qz9c Qza1 Qz505 Qz8e Qz1e Qz9d Qz640.
Import Qz641 Qz1d4 Qz3ce.
Import Qzc8 Qzc7 Qza2.
Import Qz642 Qzc1 Qzbc.
Import Qz643.
Import Qz644 Qzd7 Qz3c2 Qze3 Qz2c1 Qz99 Qzb8 Qzaf Qzb0.
Import Parameters.
Import Qz645 Qz96.
Import Qz648 Qz649 Qz64a Qz1d5 Qz424 Qz2c1 Qz163 Qz258 ProtectedGlobal Qz8e Qzc7 Qz7c Qz2ef Qz11 Qz1e2.
Import alignment.
Definition first_header_loop:=match header_loop_setup with Dec _ _ _ (Seq lp _)=>lp|_=>panLang.Skip end.
Definition header_step:=match first_header_loop with While _ b=>b|_=>panLang.Skip end.
Definition header_raw:=panLang.Load One(indexed_address(strlit "arr")(strlit "i")16).
Definition header_size_addr:=Op Add[loc "arr";Panop Mul[loc "i";panLang.Const(n2w 16)];panLang.Const(n2w 8)]:exp 64.
Definition header_len:=panLang.Load One header_size_addr.
Definition header_slot:=indexed_address(strlit "hs")(strlit "i")8.
Definition digest_slot:=indexed_address(strlit "hashes")(strlit "i")32.
Definition header_hash_cmd:=discard "keccak256"[header_raw;header_len;digest_slot].
Definition header_advance:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)):prog 64.
Definition header_writes:=Seq(panLang.Store header_slot(loc "h"))(Seq header_hash_cmd header_advance).
Example header_iteration_shape:header_step=DecCall(strlit "h") One(strlit "decode_header")[header_raw;header_len]header_writes.
Proof. reflexivity. Qed.
Definition digest_state_keys:=map strlit ["keccak_st";"keccak_pad"].
Definition arena_state_keys:=map strlit ["heap_ptr";"frame_mem_ptr";"scratch_ptr"].
Example header_global_checks:
forallb(fun k=>call_global_check k(preserves_key k 12)header_step)digest_state_keys=true /\
forallb(fun k=>call_global_check k(preserves_key k 8)header_writes)arena_state_keys=true /\
forallb(fun k=>call_global_check k(preserves_key k 12)(function_body guestFn_decode_header))digest_state_keys=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma checked_global_list {F} ks depth p (s t:state 64 F) r:forallb(fun k=>call_global_check k(preserves_key k depth)p)ks=true ->
code s=guest_table ->evaluate(p,s)=(r,t) ->forall k,In k ks ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof. intros Q C E k InK;rewrite forallb_forall in Q;exact(full_globals_sound k _ (@preserves_key_sound F k depth) p (Q _ InK) s t r C E). Qed.
Lemma header_slot_position ptr i stride:w2n ptr+i*stride<dimword 64 ->
w2n(indexed_word ptr(n2w i)stride)=w2n ptr+i*stride.
Proof. intro Fit;unfold indexed_word;rewrite word_mul_n2w,frame_slot_offset by lia;reflexivity. Qed.
Lemma hash_header_output {F}(s t:state 64 F) st pad out a:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s digest_slot=Some(ValWord out) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->
w2n a+8<=w2n out ->w2n out+32<=dimword 64 ->evaluate(header_hash_cmd,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D As Ap S P Sep Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & val & z & Args & _).
change(extra.OPT_MMAP(eval s)[header_raw;header_len;digest_slot]=Some vs) in Args;cbn [extra.OPT_MMAP] in Args.
destruct(eval s header_raw);[|discriminate Args];destruct(eval s header_len) as[w|] eqn:Len;[|discriminate Args].
destruct(scalar_load_word _ _ _ Len) as(n & ->).
exact(keccak_preserves_low_cell s t header_raw header_len digest_slot st pad out n a C St Pad D Len As Ap S P Sep Room E).
Qed.
Theorem header_writes_preserve {F}(s t:state 64 F) hs hashes i st pad a:
mapped s ->has_word s(strlit "hs")hs ->has_word s(strlit "hashes")hashes ->has_word s(strlit "i")(n2w i) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->
w2n hs+i*8+8<=w2n hashes ->w2n hashes+i*32+32<=dimword 64 ->
evaluate(header_writes,s)=(None,t) ->memory t a=memory s a /\has_word t(strlit "i")(n2w(i+1)).
Proof.
intros M Hs Hashes I St Pad As Ap S P Sep Hroom Droom E.
destruct(seq_done _ _ _ _ E) as(v & Store & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Hash & Inc).
destruct(store_keeps_bindings _ _ _ _ Store) as(Lv & Gv).
assert(Mem:memory v a=memory s a).
{ refine(store_above s v header_slot (loc "h") (indexed_word hs(n2w i)8) (w2n hs) M (indexed_eval _ _ _ _ _ _ Hs I) _ Store a ltac:(lia)).
rewrite header_slot_position by(pose proof(w2n_lt hashes);lia);lia. }
assert(Iv:has_word v(strlit "i")(n2w i)) by(unfold has_word;rewrite Lv;exact I).
assert(Hv:has_word v(strlit "hashes")hashes) by(unfold has_word;rewrite Lv;exact Hashes).
assert(Dpos:w2n(indexed_word hashes(n2w i)32)=w2n hashes+i*32) by(apply header_slot_position;lia).
pose proof(hash_header_output v z st pad (indexed_word hashes(n2w i)32) a
(eq_trans(evaluate_code_invariant _ _ _ _ Store)(proj1 M)) ltac:(rewrite Gv;exact St) ltac:(rewrite Gv;exact Pad)
(indexed_eval _ _ _ _ _ _ Hv Iv) As Ap S P ltac:(lia) ltac:(lia) Hash) as Kept.
assert(Iz:has_word z(strlit "i")(n2w i)) by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Hash);exact Iv).
destruct(assignment_state _ _ _ _ Inc) as(w & V & ->);rewrite(increment_eval _ _ _ _ Iz),word_add_n2w in V;injection V as <-.
split;[exact(eq_trans Kept Mem)|apply bind_same].
Qed.
End Qz64b.

Module Qz64c.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Import Qz63f Qz1a0.
Import Qz1df Qzc0 Qz9c Qza1 Qz505 Qz8e Qz1e Qz9d Qz640.
Import Qz641 Qz1d4 Qz3ce.
Import Qzc8 Qzc7 Qza2.
Import Qz642 Qzc1 Qzbc.
Import Qz643.
Import Qz644 Qzd7 Qz3c2 Qze3 Qz2c1 Qz99 Qzb8 Qzaf Qzb0.
Import Parameters.
Import Qz645 Qz96.
Import Qz648 Qz649 Qz64a Qz1d5 Qz424 Qz2c1 Qz163 Qz258 ProtectedGlobal Qz8e Qzc7 Qz7c Qz2ef Qz11 Qz1e2.
Import alignment.
Import Qz64b Qz2f5 Qz8a.
Theorem header_step_frame {F}(s t:state 64 F) hs hashes hp fp sp i st pad a:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "hs")hs ->has_word s(strlit "hashes")hashes ->has_word s(strlit "i")(n2w i) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->
w2n hs+i*8+8<=w2n hashes ->w2n hashes+i*32+32<=w2n hp ->
evaluate(header_step,s)=(None,t) ->exists end_,w2n hp<=w2n end_ /\arena_pointers t end_ fp sp /\ordered_arenas end_ fp sp /\
memory t a=memory s a /\has_word t(strlit "i")(n2w(i+1)).
Proof.
intros M P O Hs Hashes I St Pad As Ap S B Low Room Fit E;rewrite header_iteration_shape in E.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & L & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_header")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_header,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(decoded_header_preserves_lower_memory F en z hp fp sp val M P O Call) as(end_ & Grow & Pz & Oz & Kept);
pose proof(mapped_preserved _ en _ _ Call M) as Mz;
pose proof(checked_global_list digest_state_keys 12 _ en z _ (proj2(proj2 header_global_checks)) (proj1 M) Call) as Gl end.
lazymatch type of Body with evaluate(_,?b)=_=>set(bound:=b) in * end.
assert(K:forall key w,key<>strlit "h" ->has_word s key w ->has_word bound key w)
by(intros key w Ne H;unfold bound;apply bind_other;[congruence|exact H]).
assert(Stb:FLOOKUP(globals bound)(strlit "keccak_st")=Some(ValWord st)) by(change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st));rewrite (Gl (strlit "keccak_st") ltac:(cbn;auto));exact St).
assert(Padb:FLOOKUP(globals bound)(strlit "keccak_pad")=Some(ValWord pad)) by(change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad));rewrite (Gl (strlit "keccak_pad") ltac:(cbn;auto));exact Pad).
destruct(header_writes_preserve bound last hs hashes i st pad a Mz (K (strlit "hs") _ ltac:(discriminate) Hs)
(K (strlit "hashes") _ ltac:(discriminate) Hashes) (K (strlit "i") _ ltac:(discriminate) I) Stb Padb As Ap S B Low Room ltac:(pose proof(w2n_lt hp);lia) Body) as(Saved & It).
pose proof(checked_global_list arena_state_keys 8 header_writes bound last None (proj1(proj2 header_global_checks)) (proj1 Mz) Body) as Keys.
exists end_;split;[exact Grow|];split.
- change(arena_pointers last end_ fp sp);unfold arena_pointers in *;destruct Pz as(H & Fp & Sp);repeat split;rewrite Keys by(cbn;auto);assumption.
- split;[exact Oz|];split;[exact(eq_trans Saved (Kept a ltac:(lia)))|].
unfold has_word;rewrite leave_other_local by discriminate;exact It.
Qed.
End Qz64c.

Module Qz64d.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Import Qz63f Qz1a0.
Import Qz1df Qzc0 Qz9c Qza1 Qz505 Qz8e Qz1e Qz9d Qz640.
Import Qz641 Qz1d4 Qz3ce.
Import Qzc8 Qzc7 Qza2.
Import Qz642 Qzc1 Qzbc.
Import Qz643.
Import Qz644 Qzd7 Qz3c2 Qze3 Qz2c1 Qz99 Qzb8 Qzaf Qzb0.
Import Parameters.
Import Qz645 Qz96.
Import Qz648 Qz649 Qz64a Qz1d5 Qz424 Qz2c1 Qz163 Qz258 ProtectedGlobal Qz8e Qzc7 Qz7c Qz2ef Qz11 Qz1e2.
Import alignment.
Import Qz64b Qz2f5.
Import Qz64c Qz10 Qzc.
Definition header_guard:exp 64:=Cmp Less(loc "i")(loc "n").
Lemma first_header_shape:first_header_loop=While header_guard header_step.
Proof. reflexivity. Qed.
Lemma header_guard_eval {F}(s:state 64 F) i n:i<=n ->n<=256 ->has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->
eval s header_guard=Some(ValWord(if i<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I N;cbn [header_guard loc eval];rewrite I,N;cbn [word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
change(INT_MIN 64) with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N i)(Z.of_N n)),(N.ltb_spec i n);lia || reflexivity.
Qed.
Theorem parsed_headers_loop {F}(s t:state 64 F) hs hashes hp fp sp i n st pad a:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "hs")hs ->has_word s(strlit "hashes")hashes ->has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->
i<=n ->n<=256 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->
w2n hs+n*8+8<=w2n hashes ->w2n hashes+n*32+32<=w2n hp ->
evaluate(first_header_loop,s)=(None,t) ->exists end_,w2n hp<=w2n end_ /\arena_pointers t end_ fp sp /\ordered_arenas end_ fp sp /\
memory t a=memory s a /\has_word t(strlit "i")(n2w n).
Proof.
remember(n-i) as left eqn:Rank;revert s hp i Rank;induction left as[left IH] using(well_founded_induction N.lt_wf_0).
intros s hp i -> M P O H D I N Le Cap St Pad As Ap S B Sep Room Fit E;rewrite first_header_shape,evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite(header_guard_eval _ _ _ Le Cap I N) in E;destruct(N.ltb_spec i n) as[More|Done].
2:{ injection E as <-;replace n with i by lia;exists hp;split;[lia|auto]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(header_step,dec_clock s)) as[[res|] z] eqn:Step.
{ pose proof(ordinary_or_raise_sound header_step eq_refl _ _ _ Step) as Flow;destruct res;contradiction || discriminate E. }
destruct(header_step_frame (dec_clock s) z hs hashes hp fp sp i st pad a M P O H D I St Pad As Ap S B Sep ltac:(lia) ltac:(lia) Step)
as(end_ & Grow & Pz & Oz & Mem & Iz).
assert(K:forall key w,Qz8e.framed key header_step=true ->has_word s key w ->has_word z key w)
by(intros key w Check Init;unfold has_word;rewrite(Qz8e.framed_sound key header_step Check _ _ _ Step Logic.I);exact Init).
pose proof(checked_global_list digest_state_keys 12 _ (dec_clock s) z _ (proj1 header_global_checks) (proj1 M) Step) as G.
destruct(IH (n-(i+1)) ltac:(lia) z end_ (i+1) eq_refl (mapped_preserved _ (dec_clock s) _ _ Step M) Pz Oz
(K (strlit "hs") hs eq_refl H) (K (strlit "hashes") hashes eq_refl D) Iz (K (strlit "n") _ eq_refl N) ltac:(lia) Cap
ltac:(rewrite G by(cbn;auto);exact St) ltac:(rewrite G by(cbn;auto);exact Pad) As Ap S B Sep Room ltac:(lia) E) as(fin & Bigger & Pf & Of & Saved & Ifin).
exists fin;split;[lia|];split;[exact Pf|];split;[exact Of|];split;[exact(eq_trans Saved Mem)|exact Ifin].
Qed.
End Qz64d.

Module Qz64e.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Import Qz63f Qz1a0.
Import Qz1df Qzc0 Qz9c Qza1 Qz505 Qz8e Qz1e Qz9d Qz640.
Import Qz641 Qz1d4 Qz3ce.
Import Qzc8 Qzc7 Qza2.
Import Qz642 Qzc1 Qzbc.
Import Qz643.
Import Qz644 Qzd7 Qz3c2 Qze3 Qz2c1 Qz99 Qzb8 Qzaf Qzb0.
Import Parameters.
Import Qz645 Qz96.
Import Qz648 Qz649 Qz64a Qz1d5 Qz424 Qz2c1 Qz163 Qz258 ProtectedGlobal Qz8e Qzc7 Qz7c Qz2ef Qz11 Qz1e2.
Import alignment.
Import Qz64b Qz2f5.
Import Qz64c Qz10 Qzc.
Import Qz64d Qz8a Qza1.
Definition header_links:=match header_loop_setup with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Example header_passes:
header_loop_setup=Dec(strlit "i") One(panLang.Const(n2w 0))(Seq first_header_loop header_links) /\
ordinary_or_raise first_header_loop=true /\arithmetic_read_only(arithmetic_reader 5)header_links=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem parsed_header_array_frame {F}(s t:state 64 F) hs hashes hp fp sp n st pad a ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "hs")hs ->has_word s(strlit "hashes")hashes ->has_word s(strlit "n")(n2w n) ->n<=256 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->
w2n hs+n*8+8<=w2n hashes ->w2n hashes+n*32+32<=w2n hp ->
evaluate(header_loop_setup,s)=(Some(panSem.Return ret),t) ->exists end_,w2n hp<=w2n end_ /\arena_pointers t end_ fp sp /\ordered_arenas end_ fp sp /\memory t a=memory s a.
Proof.
intros M P O H D N Cap St Pad As Ap S B Sep Span Fit E.
destruct header_passes as(Shape & Ordinary & Read);rewrite Shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(val & last & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en) in * end.
destruct(seq_return_after first_header_loop header_links entry last ret (fun s t v R=>ordinary_or_raise_sound _ Ordinary s t _ R) Body) as(z & Scan & Link).
assert(K:forall key w,key<>strlit "i" ->has_word s key w ->has_word entry key w) by(intros key w Ne V;apply bind_other;[congruence|exact V]).
destruct(parsed_headers_loop entry z hs hashes hp fp sp 0 n st pad a M P O
(K (strlit "hs") hs ltac:(discriminate) H) (K (strlit "hashes") hashes ltac:(discriminate) D) (bind_same _ _ _)
(K (strlit "n") _ ltac:(discriminate) N) ltac:(lia) Cap St Pad As Ap S B Sep Span Fit Scan)
as(end_ & Room & Pz & Oz & Mem & _).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) _ Read _ _ _ (eq_trans(evaluate_code_invariant _ _ _ _ Scan)(proj1 M)) Link) as Eq.
unfold memory_globals in Eq;injection Eq as Ml Gl.
exists end_;split;[exact Room|];split;[change(arena_pointers last end_ fp sp);unfold arena_pointers;rewrite Gl;exact Pz|].
split;[exact Oz|exact(eq_trans(f_equal(fun m=>m a)Ml)Mem)].
Qed.
End Qz64e.

Module Qz64f.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Import Qz63f Qz1a0.
Import Qz1df Qzc0 Qz9c Qza1 Qz505 Qz8e Qz1e Qz9d Qz640.
Import Qz641 Qz1d4 Qz3ce.
Import Qzc8 Qzc7 Qza2.
Import Qz642 Qzc1 Qzbc.
Import Qz643.
Import Qz644 Qzd7 Qz3c2 Qze3 Qz2c1 Qz99 Qzb8 Qzaf Qzb0.
Import Parameters.
Import Qz645 Qz96.
Import Qz648 Qz649 Qz64a Qz1d5 Qz424 Qz2c1 Qz163 Qz258 ProtectedGlobal Qz8e Qzc7 Qz7c Qz2ef Qz11 Qz1e2.
Import alignment.
Import Qz64b Qz2f5.
Import Qz64c Qz10 Qzc.
Import Qz64d Qz8a Qza1.
Import Qz64e Qza7 Qza6 Qz91 Qz98 Qza8 Qz25 Qz73 Qz265 Qzfc Qzf6 Qz6f Qzeb Qz76 Qz96 Qzb.
Definition header_primitive_prices:=match FLOOKUP(rlp_item_prices validator_body_ticks)(strlit "rlp_item_total") with
|Some ticks=>validation_table((2+ticks)*18446744073709551616)|None=>FEMPTY end.
Lemma header_primitive_prices_sound {F}:@term_sound F header_primitive_prices.
Proof.
destruct(item_price_exists validator_body_ticks) as(i & Q);unfold header_primitive_prices;rewrite Q.
apply(validation_table_sound _ (rlp_count_from_progress i (rlp_item_prices_sound _ (@validator_body_callee F) _ _ Q) guest_count_advances)).
Qed.
Definition header_link_body:=match header_links with Seq _ (Seq(While _ b)_)=>b|_=>panLang.Skip end.
Definition price_header_body p:=normal_quote(routine_price header_primitive_prices)p.
Definition parse_per_header:=Eval vm_compute in match price_header_body header_step with Some n=>n|_=>0 end.
Definition link_per_header:=Eval vm_compute in match price_header_body header_link_body with Some n=>n|_=>0 end.
Example header_body_quotes:price_header_body header_step=Some parse_per_header /\price_header_body header_link_body=Some link_per_header.
Proof. vm_compute;split;reflexivity. Qed.
Lemma priced_header_body {F} p price:price_header_body p=Some price ->@fine_budget F statement_steps p price.
Proof. apply(normal_quote_sound _ (routine_price_sound _ (@header_primitive_prices_sound F))). Qed.
Definition header_loop_price p price n:=statement_steps(While header_guard p)+(statement_steps(While header_guard p)+price)*n.
Lemma counted_header_work {F} p price:
nested_stride(strlit "i")p=Some 1 ->nested_stride(strlit "n")p=Some 0 ->
@fine_budget F statement_steps p price ->forall(s t:state 64 F) i n r k,mapped s ->
has_word s(strlit "i")(n2w i) ->has_word s(strlit "n")(n2w n) ->i<=257 ->n<=256 ->
evaluate(While header_guard p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps(While header_guard p)s=Some k ->
k<=header_loop_price p price(n-i).
Proof.
intros Inc Const Price s t i n r k M I N Small Cap E Nt W.
refine(ranked_fine_work statement_steps header_guard p (fun st j=>mapped st /\has_word st(strlit "n")(n2w n) /\
exists x,x<=257 /\has_word st(strlit "i")(n2w x) /\j=n-x) price _ (n-i) s r t _ E Nt k W).
2:{ split;[exact M|];split;[exact N|exists i;auto]. }
intros st j w res u (Map & Count & x & Bnd & Ix & ->) G NZ Clock Body Ok;split;[intros h H;exact(Price (dec_clock st) res u h Map Body Ok H)|].
assert(Lt:x<n).
{ cbn [header_guard loc eval] in G;rewrite Ix,Count in G;cbn [word_cmp ValWord] in G;rewrite word_lt_Zs in G;unfold Zs in G.
rewrite !w2n_n2w,!N.mod_small in G by(change(dimword 64) with 18446744073709551616;lia).
change(INT_MIN 64) with 9223372036854775808 in G;destruct(N.leb_spec 9223372036854775808 x);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N x)(Z.of_N n));[lia|injection G as <-;contradiction]. }
pose proof(nested_stride_sound _ _ _ Inc (dec_clock st) _ Ix) as D.
pose proof(nested_stride_sound _ _ _ Const (dec_clock st) _ Count) as Stay.
rewrite Body in D,Stay;destruct res as[rr|];[destruct rr|];try solve[lia|contradiction].
all:rewrite (proj1 WORD_ADD_0) in Stay;rewrite word_add_n2w in D;exists(n-(x+1));split;[lia|];split;[exact(mapped_preserved _ (dec_clock st) _ _ Body Map)|];split;[exact Stay|exists(x+1);split;[lia|auto]].
Qed.
Example header_step_counters:
nested_stride(strlit "i")header_step=Some 1 /\nested_stride(strlit "n")header_step=Some 0 /\
nested_stride(strlit "i")header_link_body=Some 1 /\nested_stride(strlit "n")header_link_body=Some 0.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz64f.

Module Qz650.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qzeb Qzec Qz6f Qz16 Qzd Qzf Qz1e Qzf6 Qzf7.
Open Scope N_scope.

Import Qzaf Qz119 Qzfc.
Import Qz124.
Import Ast.
Import Qz125 Qzed Qz117 Qz116.
Import Qz1ec Qzad Qz104.
Local Opaque guest_table.
Import Qz1ed Qz1f2.
Import Qz1f3.
Import Qz1f4.
Import Qz1d0.
Lemma seq_work_after {F} p q (s:state 64 F) a b :
work_at s p a -> (forall u,evaluate(p,s)=(None,u) -> work_at u q b) ->
work_at s (Seq p q) (1+(a+b)).
Proof.
intros left right r t k E good W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct (evaluate(p,s)) as [[z|] u] eqn:L;rewrite <-?source_work_unfold in W;
destruct (source_work_total statement_steps p s) as [j J];rewrite J in W.
- injection E as <- <-;pose proof (left _ _ _ L good J);injection W as <-;change (1+j<=1+(a+b));lia.
- destruct (source_work_total statement_steps q u) as [h H];rewrite H in W.
pose proof (left _ _ _ L ltac:(discriminate) J);pose proof (right _ eq_refl _ _ _ E good H).
injection W as <-;change (1+(j+h)<=1+(a+b));lia.
Qed.
Lemma local_write_tail {F} key e q (s:state 64 F) b :
(forall v,eval s e=Some v -> evaluate(Assign Local key e,s)=(None,set_var key v s) ->
work_at (set_var key v s) q b) ->
work_at s (Seq (Assign Local key e) q) (1+(statement_steps (Assign Local key e)+b)).
Proof.
intros After;apply seq_work_after.
- intros r t j _ _ W;rewrite source_work_unfold in W;cbn [work_layer] in W;injection W as <-;rewrite N.add_0_r;reflexivity.
- intros u Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|] eqn:V;[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate];injection E as <-;exact (After _ eq_refl Run).
Qed.

Lemma reached_decl_work {F} root (start:state 64 F) key sh e p (s t:state 64 F) r k n :
reached root start (Dec key sh e p) s -> (forall v,eval s e=Some v -> reached root start p (set_var key v s) -> forall u o h,
evaluate(p,set_var key v s)=(o,u) -> o<>Some TimeOut -> source_work statement_steps p (set_var key v s)=Some h -> h<=n) ->
evaluate(Dec key sh e p,s)=(r,t) -> r<>Some TimeOut -> source_work statement_steps (Dec key sh e p) s=Some k ->
k<=(1+operand_steps e)+n.
Proof.
intros R step E ok W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s e) as [v|] eqn:V;[destruct (bool_decide _) eqn:Sh|];try solve [injection W as <-;cbn [statement_steps];lia].
destruct (source_work_total statement_steps p (set_var key v s)) as [h H].
rewrite <-source_work_unfold in W;change (prefix_grade (statement_steps (Dec key sh e p)) (source_work statement_steps p (set_var key v s))=Some k) in W;rewrite H in W;destruct (evaluate(p,set_locals (locals s |+ (key,v)) s)) as [res u] eqn:B.
injection E as <- _;pose proof (step v eq_refl (reached_child _ _ _ _ _ _ R (dec_run _ _ _ _ _ _ V (proj1(bool_decide_spec _) Sh))) _ _ _ B ok H);injection W as <-;apply N.add_le_mono_l;assumption.
all: injection W as <-;change ((1+operand_steps e)+0<=(1+operand_steps e)+n);apply N.add_le_mono_l;lia.
Qed.
End Qz650.

Module Qz651.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Import Qz63f Qz1a0.
Import Qz1df Qzc0 Qz9c Qza1 Qz505 Qz8e Qz1e Qz9d Qz640.
Import Qz641 Qz1d4 Qz3ce.
Import Qzc8 Qzc7 Qza2.
Import Qz642 Qzc1 Qzbc.
Import Qz643.
Import Qz644 Qzd7 Qz3c2 Qze3 Qz2c1 Qz99 Qzb8 Qzaf Qzb0.
Import Parameters.
Import Qz645 Qz96.
Import Qz648 Qz649 Qz64a Qz1d5 Qz424 Qz2c1 Qz163 Qz258 ProtectedGlobal Qz8e Qzc7 Qz7c Qz2ef Qz11 Qz1e2.
Import alignment.
Import Qz64b Qz2f5.
Import Qz64c Qz10 Qzc.
Import Qz64d Qz8a Qza1.
Import Qz64e Qza7 Qza6 Qz91 Qz98 Qza8 Qz25 Qz73 Qz265 Qzfc Qzf6 Qz6f Qzeb Qz76 Qz96 Qzb.
Import Qz64f Qz119 Qz125 Qz650 Qz104 Qz20d Qz63f Qz63e Qzb0.
Definition header_link_start:=Assign Local(strlit "i")(panLang.Const(n2w 1)):prog 64.
Definition header_table_result:=panLang.Return(panLang.RStruct[loc "hs";loc "hashes"]):prog 64.
Definition header_link_loop:=While header_guard header_link_body.
Example header_links_exact:header_links=Seq header_link_start(Seq header_link_loop header_table_result).
Proof. reflexivity. Qed.
Definition small_quote:=normal_quote(fun _=>None).
Lemma small_budget {F} p price:small_quote p=Some price ->@fine_budget F statement_steps p price.
Proof. apply(normal_quote_sound (fun _=>None));intros f ps b sh n D H;discriminate H. Qed.
Definition small_header_price p:=match small_quote p with Some price=>price|_=>0 end.
Definition header_link_grade:=1+(small_header_price header_link_start+(1+(header_loop_price header_link_body link_per_header 255+small_header_price header_table_result))).
Definition header_parse_grade:=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(header_loop_price header_step parse_per_header 256+header_link_grade)).
Lemma header_link_work {F}(s:state 64 F)n:mapped s ->has_word s(strlit "n")(n2w n) ->n<=256 ->
Qz119.work_at s header_links header_link_grade.
Proof.
intros M N Cap;rewrite header_links_exact;unfold header_link_grade;apply seq_work_after.
- exact(fun r t k=>@small_budget F header_link_start (small_header_price header_link_start) eq_refl s r t k M).
- intros u Assigned;destruct(assignment_state _ _ _ _ Assigned) as(w & V & ->);injection V as <-.
eapply sequence_work_at;[exact M| |exact(@small_budget F header_table_result (small_header_price header_table_result) eq_refl)].
intros r t k E Good W;destruct header_step_counters as(_ & _ & Inc & Stay).
eapply N.le_trans;[exact(counted_header_work _ _ Inc Stay (@priced_header_body F _ _ (proj2 header_body_quotes))
(set_var(strlit "i")(ValWord(n2w 1))s) t 1 n r k M (bind_same _ _ _) (bind_other s (strlit "i") _ (strlit "n") _ ltac:(discriminate) N) ltac:(lia) Cap E Good W)|].
unfold header_loop_price;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
Lemma header_parse_work {F}(s:state 64 F)n:mapped s ->has_word s(strlit "n")(n2w n) ->n<=256 ->
Qz119.work_at s header_loop_setup header_parse_grade.
Proof.
intros M N Cap;rewrite(proj1 header_passes);intros r t k E Nt W.
eapply fine_decl_at;[|exact E|exact Nt|exact W];intros v V;injection V as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
assert(Nen:has_word en(strlit "n")(n2w n)) by(apply bind_other;[discriminate|exact N]).
intros z0 out0 j0 Run0 Good0 Work0;refine(seq_work_after first_header_loop header_links en _ _ _ _ out0 z0 j0 Run0 Good0 Work0).
- intros out z j Run Good Work;rewrite first_header_shape in Run,Work;destruct header_step_counters as(Inc & Stay & _).
eapply N.le_trans;[exact(counted_header_work _ _ Inc Stay (@priced_header_body F _ _ (proj1 header_body_quotes))
en z 0 n out j M (bind_same _ _ _) Nen ltac:(lia) Cap Run Good Work)|].
unfold header_loop_price;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
- intros z Pass;apply(header_link_work z n (mapped_preserved _ en _ _ Pass M));[|exact Cap].
unfold has_word;rewrite(Qz8e.framed_sound (strlit "n") first_header_loop eq_refl _ _ _ Pass Logic.I);exact Nen.
Qed.
End Qz651.

Module Qz652.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz637 Qz5f0 Qz248 Qz1e3 Qz14 Qz2ef Qz1e0 Qz459 Qz509.
Import Qz63d Qz12c Qz2c0 Qz2bf Qz3b0.
Import Qz63f Qz1a0.
Import Qz1df Qzc0 Qz9c Qza1 Qz505 Qz8e Qz1e Qz9d Qz640.
Import Qz641 Qz1d4 Qz3ce.
Import Qzc8 Qzc7 Qza2.
Import Qz642 Qzc1 Qzbc.
Import Qz643.
Import Qz644 Qzd7 Qz3c2 Qze3 Qz2c1 Qz99 Qzb8 Qzaf Qzb0.
Import Parameters.
Import Qz645 Qz96.
Import Qz648 Qz649 Qz64a Qz1d5 Qz424 Qz2c1 Qz163 Qz258 ProtectedGlobal Qz8e Qzc7 Qz7c Qz2ef Qz11 Qz1e2.
Import alignment.
Import Qz64b Qz2f5.
Import Qz64c Qz10 Qzc.
Import Qz64d Qz8a Qza1.
Import Qz64e Qza7 Qza6 Qz91 Qz98 Qza8 Qz25 Qz73 Qz265 Qzfc Qzf6 Qz6f Qzeb Qz76 Qz96 Qzb.
Import Qz64f Qz119 Qz125 Qz650 Qz104 Qz20d Qz63f Qz63e Qzb0.
Import Qz651.
Definition header_cap_guard:=match headers_body with Seq g _=>g|_=>panLang.Skip end.
Definition header_allocation k stride q:=DecCall k One(strlit "alloc")[header_area_size stride]q.
Definition header_hash_binding:=header_allocation(strlit "hashes")32 header_loop_setup.
Definition header_hs_binding:=header_allocation(strlit "hs")8 header_hash_binding.
Definition header_alloc_cost:=Eval vm_compute in match routine_price header_primitive_prices(strlit "alloc") with Some x=>x|_=>0 end.
Example header_alloc_price:routine_price header_primitive_prices(strlit "alloc")=Some header_alloc_cost.
Proof. vm_compute;reflexivity. Qed.
Definition alloc_header_grade k stride tail n:=statement_steps(header_allocation k stride tail)+(header_alloc_cost+n).
Lemma priced_header_alloc {F}(s:state 64 F) key stride q grade n:
key<>strlit "n" ->mapped s ->has_word s(strlit "n")(n2w n) ->
(forall u:state 64 F,mapped u ->has_word u(strlit "n")(n2w n) ->Qz119.work_at u q grade) ->
Qz119.work_at s (header_allocation key stride q)(alloc_header_grade key stride q grade).
Proof.
intros Ne M N Q;apply(returned_binding_work_at _ _ _ _ _ _ _ s (fun _ _=>True));[exact M| |].
- intros ps b rt ls Decl;split;[|auto].
intros r t k;exact(routine_price_sound _ (@header_primitive_prices_sound F) _ _ _ _ _ Decl header_alloc_price (set_locals ls(dec_clock s)) r t k M).
- intros u v Mu _;apply Q;[exact Mu|apply bind_other;[exact Ne|exact N]].
Qed.
Lemma header_cap_normal {F}(s u:state 64 F):evaluate(header_cap_guard,s)=(None,u) ->
exists n,u=s /\has_word s(strlit "n")(n2w n) /\n<=256.
Proof.
change(header_cap_guard) with (If(Cmp Lower(panLang.Const(n2w 256))(loc "n"))(Raise(strlit "BlockErr")(panLang.Const(n2w 1)))panLang.Skip).
rewrite evaluate_eqn;cbn [evaluate_body].
destruct(eval s(Cmp Lower(panLang.Const(n2w 256))(loc "n"))) as[[[w]| |]|] eqn:G;try discriminate.
destruct(negb(bool_decide(w=n2w 0))) eqn:Z.
- rewrite evaluate_eqn;cbn [evaluate_body eval];destruct(FLOOKUP _ _);try discriminate;destruct(_ && _)%bool;discriminate.
- rewrite evaluate_eqn;cbn [evaluate_body];intros [= <-];apply Bool.negb_false_iff in Z;apply bool_decide_spec in Z;subst w.
destruct(cmp_lower_false _ _ _ G) as(x & y & X & Y & Size);injection X as <-.
exists(w2n y);rewrite n2w_w2n;auto.
Qed.
Definition capped_headers_grade:=1+(small_header_price header_cap_guard+
alloc_header_grade(strlit "hs")8 header_hash_binding(alloc_header_grade(strlit "hashes")32 header_loop_setup header_parse_grade)).
Theorem capped_headers_work {F}:@fine_budget F statement_steps headers_body capped_headers_grade.
Proof.
intros s r t k M E Nt W;change headers_body with(Seq header_cap_guard header_hs_binding) in E,W.
refine(seq_work_after header_cap_guard header_hs_binding s _ _ _ _ r t k E Nt W).
- exact(fun r t k=>@small_budget F header_cap_guard (small_header_price header_cap_guard) eq_refl s r t k M).
- intros u G;destruct(header_cap_normal _ _ G) as(n & -> & N & Cap).
apply(priced_header_alloc _ _ _ _ _ n);[discriminate|exact M|exact N|].
intros a Ma Na;apply(priced_header_alloc _ _ _ _ _ n);[discriminate|exact Ma|exact Na|].
intros b Mb Nb;exact(header_parse_work b n Mb Nb Cap).
Qed.
End Qz652.

Module Qz653.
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
Import Qzd Qzb Qzf Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz265 Qz263 Qzaa Qz6f Qzfc Qz81 Qz7e Qz25.
Definition database_rows:=match db_tail with DecCall _ _ _ _ (Dec _ _ _ (Seq (While g b) _))=>(g,b)|_=>(panLang.Const(n2w 0),panLang.Skip) end.
Import Parameters SourceSemantics.
Import Qzc Qz16 Qz1e Qz73 Qz71 Qz76 Qz77 Qz1c Qz74 Qz8a Qz8b Qz8d Qzf6 Qz8e Qz22.
Definition row_work:=4621034542786344334083133964418385287093167.
Lemma database_row_work {F}:@fine_budget F statement_steps (snd database_rows) row_work.
Proof. apply(normal_quote_sound attempt_fixed_prices attempt_fixed_sound);vm_compute;reflexivity. Qed.
End Qz653.

Module Qz654.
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
Import Qzd Qzb Qzf Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz265 Qz263 Qzaa Qz6f Qzfc Qz81 Qz7e Qz25.
Import Qz653.
Import Parameters SourceSemantics.
Import Qzc Qz16 Qz1e Qz73 Qz71 Qz76 Qz77 Qz1c Qz74 Qz8a Qz8b Qz8d Qzf6 Qz8e Qz22.
Lemma indexed_row_window {F} guard body base key scale stride byte b :
(forall (s t:state 64 F) r,evaluate(body,s)=(r,t) ->(r=None \/ r=Some panSem.Continue) -> exists v,eval s(access_load byte(indexed_address base key scale))=Some v) ->
nested_stride base body=Some 0 -> nested_stride key body=Some stride ->
0<stride*scale<=32 -> @fine_budget F statement_steps body b ->
let cost:=statement_steps (While guard body) in @fine_budget F statement_steps (While guard body) (cost+(cost+b)*window_budget (stride*scale)).
Proof.
intros read base_fixed step range price cost s r t h M E good W.
set (rank:=fun st:state 64 F=>1+index_rank base key scale stride st).
assert (bound:h<=cost+(cost+b)*rank s).
{ eapply (ranked_fine_work statement_steps guard body (fun st k=>mapped st /\ k=rank st) b);
[|split;[exact M|reflexivity]|exact E|exact good|exact W].
intros st k v res u [Map ->] G nz clk B nt.
split;[intros j;exact (price (dec_clock st) res u j Map B nt)|].
destruct res as [res|];[destruct res|];try solve [unfold rank;lia].
all: destruct (read _ _ _ B ltac:(auto)) as [val V];
destruct (loaded_inside _ _ (dec_clock st) _ (proj2 Map) V) as (w & A & inside);
destruct (indexed_inputs _ _ _ _ _ A) as (p & i & P & I & Eq);injection Eq as ->.
- pose proof (nested_stride_sound _ _ _ step (dec_clock st) i I) as delta;rewrite B in delta;exact (False_ind _ delta).
- pose proof (nested_stride_sound _ _ _ base_fixed (dec_clock st) p P) as p';rewrite B,(proj1 WORD_ADD_0) in p'.
pose proof (nested_stride_sound _ _ _ step (dec_clock st) i I) as i';rewrite B in i'.
exists (rank u);split;[|split;[exact (mapped_preserved _ _ _ _ B Map)|reflexivity]].
unfold rank,index_rank;rewrite (indexed_eval _ _ _ _ _ scale p' i'),indexed_addr_advance.
unfold dec_clock in A;rewrite eval_set_clock in A.
rewrite A;cbn [ValWord];apply N.add_lt_mono_l,arena_rank_decreases;assumption.
}
unfold rank,index_rank in bound. eapply N.le_trans;[exact bound|];apply N.add_le_mono_l,N.mul_le_mono_l.
unfold window_budget;destruct (eval s _) as [[[w]|fs|nm fs]|];try lia.
unfold arena_rank;apply N.add_le_mono_l,N.Div0.div_le_mono;lia.
Qed.
Lemma database_reads_descriptor {F}(s t:state 64 F) r:evaluate(snd database_rows,s)=(r,t) ->(r=None \/r=Some panSem.Continue) ->
exists v,eval s(access_load false(indexed_address(strlit "slice_arr")(strlit "i")16))=Some v.
Proof.
intros E Active;change(snd database_rows) with (match snd database_rows with Seq a b=>Seq a b|p=>p end) in E.
lazymatch type of E with _=>set(a:=match snd database_rows with Seq a _=>a|_=>panLang.Skip end);set(b:=match snd database_rows with Seq _ b=>b|_=>panLang.Skip end);change(evaluate(Seq a b,s)=(r,t)) in E end.
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn a) in E;unfold a in E;cbn [snd database_rows db_tail function_body guestFn_nodedb_build body evaluate_body extra.OPT_MMAP] in E.
destruct(eval s(access_load false(indexed_address(strlit "slice_arr")(strlit "i")16))) as[v|] eqn:V;[eauto|].
change(eval s(panLang.Load One(indexed_address(strlit "slice_arr")(strlit "i")16))=None) in V.
change(eval s(panLang.Load One(Op Add[Var Local(strlit "slice_arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)]]))=None) in V;rewrite V in E;destruct Active as[->| ->];discriminate.
Qed.
Lemma database_row_loop_work {F}:let g:=fst database_rows in let b:=snd database_rows in
@fine_budget F statement_steps (While g b) (statement_steps(While g b)+(statement_steps(While g b)+row_work)*window_budget 16).
Proof.
apply(indexed_row_window _ _ (strlit "slice_arr")(strlit "i")16 1 false row_work);
[apply database_reads_descriptor|reflexivity|reflexivity|split;reflexivity || discriminate|apply database_row_work].
Qed.
End Qz654.

Module Qz655.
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
Import Qzd Qzb Qzf Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz25 Qz7e.
Import Qz21f Qzf6 Qz1e Qz6f.
Lemma database_doubling_ticks {F}:@terminating_budget F db_capacity 64.
Proof.
intros s r t M E Nt;destruct(FLOOKUP(locals s)(strlit "cap")) as[[[cap]| | ]|] eqn:C.
1:exact(bounded_doubling db_test (strlit "cap") 64 s cap r t C ltac:(apply LSL_LIMIT;reflexivity) E Nt).
all: change(evaluate(While db_test(double_local(strlit "cap")),s)=(r,t)) in E;
rewrite(evaluate_eqn(While _ _)) in E;cbn [evaluate_body] in E;
cbn [db_test db_capacity function_body guestFn_nodedb_build body eval] in E;rewrite C in E;injection E as <- <-;lia.
Qed.
Definition doubling_work:=segment_price db_capacity 64.
Lemma database_doubling_work {F}:@fine_budget F statement_steps db_capacity doubling_work.
Proof. exact(tick_work db_capacity 64 eq_refl database_doubling_ticks). Qed.
End Qz655.

Module Qz656.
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
Import Qzd Qzb Qzf Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz265 Qz263 Qzaa Qz6f Qzfc Qz81 Qz7e Qz25.
Import Qz1c Qz653 Qz654 Qz655 Qzf6 Qz1e.
Definition database_loop_extra (g:exp 64)(b:prog 64):=
match g with Cmp _ (Var Local k) _ =>Some(if bool_decide(k=strlit "cap") then doubling_work
else (statement_steps(While g b)+row_work)*window_budget 16)|_=>None end.
Definition database_constructor f:=if bool_decide(f=strlit "htab_new") then Some 163065 else None.
Definition fine_database_quote:=normal_quote_using database_loop_extra database_constructor (function_body guestFn_nodedb_build).
Definition fine_database_work:=Eval vm_compute in match fine_database_quote with Some n=>n|None=>0 end.
Lemma database_constructor_sound {F}:@normal_env F database_constructor.
Proof.
intros f ps p sh n D;unfold database_constructor;destruct(bool_decide _) eqn:B;[apply bool_decide_spec in B;subst f|discriminate].
intros [= <-];apply(attempt_fixed_sound _ _ _ _ _ D);vm_compute;reflexivity.
Qed.
Theorem fine_database_work_sound {F}:@fine_budget F statement_steps (function_body guestFn_nodedb_build) fine_database_work.
Proof.
apply(@normal_quote_using_sound F database_loop_extra database_constructor database_constructor_sound);
[|vm_compute;reflexivity].
unfold function_body;cbn [guestFn_nodedb_build body loop_obligations];split.
- intros extra [= <-] s r t k M E Nt W;pose proof(@database_doubling_work F s r t k M E Nt W) as Cost.
eapply N.le_trans;[exact Cost|apply N.le_add_l].
- split;[|exact Logic.I];intros extra [= <-];exact database_row_loop_work.
Qed.
End Qz656.

Module Qz657.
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
Import Qz11 Qzb Qzd Qzfc Qz145 Qz119 Qz6f Qz1e Qzf Qz16 Qz116 Qz175 Qz18d Qz125 Qzf6 Qz13 Qz14 Qz1eb Qzc Qzf7 Qzec Qzeb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz20c Qz20d Qz20b Qz124 Qz1c8 Qz1c7 Qz1ae Qz104.
Import Qz20e.
Import Qz21e Qz25 Qz117 Qz73 Qz24.
Import list.

Import Qz21f Qz84 Qza8 Qz20e Qz1d0.
Import Qz265 Qz264 Qz263 Qz652 Qz63f.
Import Qz81 Qz656.
Definition capped_static_prices f:=if bool_decide(f=strlit "validate_headers") then Some capped_headers_grade else if bool_decide(f=strlit "nodedb_build") then Some fine_database_work else attempt_fixed_prices f.
Lemma capped_static_sound {F}:@normal_env F capped_static_prices.
Proof.
intros f args p sh n D;unfold capped_static_prices;destruct(bool_decide(f=strlit "validate_headers")) eqn:B.
2:{ destruct(bool_decide(f=strlit "nodedb_build")) eqn:Db;[|exact(attempt_fixed_sound _ _ _ _ _ D)].
apply bool_decide_spec in Db;subst f;intros [= <-].
rewrite(proj2(proj2 database_declarations)) in D;injection D as _ <- _;apply fine_database_work_sound. }
apply bool_decide_spec in B;subst f;intros [= <-].
assert(L:FLOOKUP guest_table(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;apply capped_headers_work.
Qed.
Definition capped_attempt_prices si ph eb f:=
if bool_decide(f=strlit "execute_block") then Some eb else
if bool_decide(f=strlit "payload_header") then Some ph else
if bool_decide(f=strlit "state_init") then Some si else if bool_decide(f=strlit "is_valid_versioned_hashes") then Some versioned_scan_price else capped_static_prices f.
Definition capped_attempt_quote si ph eb:=normal_quote (capped_attempt_prices si ph eb) (function_body guestFn_run_attempt).
Definition capped_open_env f:=
if bool_decide(f=strlit "execute_block") || bool_decide(f=strlit "payload_header") || bool_decide(f=strlit "state_init")
then Some(0,[f]) else option_map static_cost (if bool_decide(f=strlit "is_valid_versioned_hashes") then Some versioned_scan_price else capped_static_prices f).
Definition capped_fixed_work:=Eval vm_compute in match fine_open_quote capped_open_env (function_body guestFn_run_attempt) with
|Some(n,_)=>n|None=>0 end.
Example capped_structure:fine_open_quote capped_open_env (function_body guestFn_run_attempt)=Some(capped_fixed_work,map strlit ["state_init";"payload_header";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Lemma capped_attempt_prices_agree si ph eb f:quoted_by (pending_price si ph eb) (capped_open_env f) (capped_attempt_prices si ph eb f).
Proof.
unfold capped_open_env,capped_attempt_prices;destruct(bool_decide(f=strlit "execute_block")) eqn:E,
(bool_decide(f=strlit "payload_header")) eqn:P,(bool_decide(f=strlit "state_init")) eqn:S;try apply static_quoted;
intros t [= <-];unfold open_value,pending_price;rewrite ?E,?P;cbn [fst snd map fold_right];rewrite ?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem capped_attempt_affine si ph eb:capped_attempt_quote si ph eb=Some(capped_fixed_work+si+ph+eb).
Proof.
pose proof(fine_open_correct _ _ _ (capped_attempt_prices_agree si ph eb) _ _ capped_structure) as Eq;unfold capped_attempt_quote.
rewrite Eq;change(Some(capped_fixed_work+(si+(ph+(eb+0))))=Some(capped_fixed_work+si+ph+eb));f_equal;lia.
Qed.
Local Opaque guestAst guest_table capped_fixed_work capped_static_prices.
Theorem capped_reached_attempt {F} root (start:state 64 F) si ph eb:
reached_budget root start (function_body guestFn_state_init) si ->
reached_budget root start (function_body guestFn_payload_header) ph ->
reached_budget root start (function_body guestFn_execute_block) eb ->
reached_budget root start (function_body guestFn_run_attempt) (capped_fixed_work+si+ph+eb).
Proof.
intros Si Ph Eb;refine(reached_quote_sound root start _ (capped_attempt_prices si ph eb) _ _ _ (default_loops _) (capped_attempt_affine si ph eb)).
intros f ps p sh n D;unfold capped_attempt_prices;destruct attempt_decls as (S & P & E & V).
destruct(bool_decide(f=strlit "execute_block")) eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros [= <-];rewrite E in D;injection D as _ <- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header")) eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros [= <-];rewrite P in D;injection D as _ <- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init")) eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros [= <-];rewrite S in D;injection D as _ <- _;exact Si. }
destruct(bool_decide(f=strlit "is_valid_versioned_hashes")) eqn:B3.
{ apply bool_decide_spec in B3;subst f;intros [= <-];rewrite V in D;injection D as _ <- _;apply everywhere_reached;exact(versioned_scan_sound _ versioned_scan_checked). }
intros Price;apply everywhere_reached;exact(capped_static_sound _ _ _ _ _ D Price).
Qed.
End Qz657.

Module Qz658.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz610 Qza1 Qz627 Qz626 Qz60e Qz628 Qz1d1 Qzd6 Qzc7 Qz99 Qz8a.
Import Qzb0 Qz638 Qz611 Qz612 Qz2ef Qz2c1 Qz163 Qz61d Qz9b Qz9d Qz1a0.
Theorem request_coordinate_data {F}(start s t:state 64 F) p wit si ret:
reached Qz15.entry_call start request_coordinates s ->code s=guest_table ->has_word s(strlit "p")p ->
has_word s(strlit "si")si ->has_word s(strlit "o_npr")(n2w 16) ->has_word s(strlit "o_wit")wit ->
evaluate(request_coordinates,s)=(Some(panSem.Return ret),t) ->
exists u last,reached Qz15.entry_call start request_payload_declarations u /\
evaluate(request_payload_declarations,u)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last /\globals u=globals s /\
has_word u(strlit "si")si /\has_word u(strlit "np")(p+n2w 16)%w /\has_word u(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(declared_data_view _ _ _ _ _ _ _ _ _ Site E) as(v & last & A & R & Run & M1).
cbn [eval extra.OPT_MMAP] in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v) in A;rewrite(proj1 WORD_ADD_0) in A;injection A as <-.
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R Run) as(n & last2 & B & R2 & Run2 & M2).
lazymatch type of B with eval ?st _=_=>set(en:=st) in * end.
assert(Oe:has_word en(strlit "o_npr")(n2w 16)) by(apply bind_other;[discriminate|exact O]).
assert(We:has_word en(strlit "o_wit")wit) by(apply bind_other;[discriminate|exact W]).
cbn [eval extra.OPT_MMAP] in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n) in B;injection B as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st) in * end.
destruct(returning_sequence request_minimum request_payload_declarations bound last2 ret eq_refl Run2) as(u & Gate & Tail).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) request_minimum eq_refl bound u None C Gate) as D.
assert(K:forall key w,has_word bound key w ->has_word u key w) by(intros key w;unfold has_word;rewrite(Qz8e.framed_sound key request_minimum eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
repeat split;apply K;unfold bound,en;repeat first[apply bind_same|apply bind_other;[discriminate|]|assumption].
Qed.
Theorem allocated_request_header {F}(start s t:state 64 F) scratch p wit si ret:
mapped start ->reached Qz15.entry_call start input_record_allocation s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s si ->
has_word s(strlit "p")p ->has_word s(strlit "o_npr")(n2w 16) ->has_word s(strlit "o_wit")wit ->
w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->evaluate(input_record_allocation,s)=(Some(panSem.Return ret),t) ->
exists b last,reached Qz15.entry_call start request_payload_declarations b /\evaluate(request_payload_declarations,b)=(Some(panSem.Return ret),last) /\
memory_globals t=memory_globals last /\globals b=globals s |+ (strlit "heap_ptr",ValWord(heap_next si(n2w 96))) /\
w2n si+96<=w2n(heap_next si(n2w 96)) /\w2n(heap_next si(n2w 96))<=w2n heap_limit /\has_word b(strlit "si")si /\
has_word b(strlit "np")(p+n2w 16)%w /\has_word b(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros M R Sc H P O W Low Fit E;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Alloc & _ & Cont & Body & ->).
injection Args as <-;unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 96) val C eq_refl Alloc) as(h & Ptr & Room & Limit & -> & Mem & G) end.
change(heap_ptr_at s h) in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-;specialize(Room Fit).
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Room.
destruct(return_after_store _ _ _ _ _ _ Body) as(a & Put & Tail);destruct(store_keeps_bindings _ _ _ _ Put) as(La & Ga).
assert(Ra:reached Qz15.entry_call start request_coordinates a) by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->has_word s key w ->has_word a key w) by(intros key w Ne V;unfold has_word;rewrite La;apply bind_other;[congruence|exact V]).
assert(Si:has_word a(strlit "si")si) by(unfold has_word;rewrite La;apply bind_same).
destruct(request_coordinate_data start a last p wit si ret Ra (proj1(path_mapped _ _ _ _ M Ra))
(Keep (strlit "p") _ ltac:(discriminate) P) Si (Keep (strlit "o_npr") _ ltac:(discriminate) O) (Keep (strlit "o_wit") _ ltac:(discriminate) W) Tail)
as(b & done_ & Rb & Run & MemLast & Gb & Sb & Np & Len).
assert(Globals:globals b=globals s |+ (strlit "heap_ptr",ValWord(heap_next si(n2w 96)))) by(rewrite Gb,Ga;exact G).
exists b,done_;split;[exact Rb|];split;[exact Run|];split;[exact MemLast|];split;[exact Globals|];auto.
Qed.
End Qz658.

Module Qz659.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz610 Qza1 Qz627 Qz626 Qz628 Qz1d1 Qzd6 Qzc7 Qz99 Qz8a.
Import Qzb0 Qz638 Qz611 Qz612 Qz2ef Qz2c1 Qz163 Qz61d Qz9b Qz9d Qz1a0.
Import Qz2c0 Qz12c Qz613 Qz60e Qz60c Qz1dd Qz96 Qz202 Qz604 Qz603.
Import Qz658 Qz9c.
Theorem outer_allocation_data {F}(start s t:state 64 F) scratch p n si (limit:word 64) ret:
mapped start ->reached Qz15.entry_call start outer_offset_site s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
heap_ptr_at s si ->has_word s(strlit "p")p ->has_word s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->
w2n p+w2n n<=w2n limit ->evaluate(outer_offset_site,s)=(Some(panSem.Return ret),t) ->
exists u last wit,reached Qz15.entry_call start input_record_allocation u /\evaluate(input_record_allocation,u)=(Some(panSem.Return ret),last) /\
memory_globals t=memory_globals last /\globals u=globals s /\has_word u(strlit "p")p /\has_word u(strlit "o_npr")(n2w 16) /\
has_word u(strlit "o_wit")wit /\w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit /\memory u=memory s.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(returning_sequence outer_check outer_bindings s t ret eq_refl E) as(a & Check & Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n]) by(cbn [extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(checked_slice_at_caller s a _ scratch (n2w 16) n 2 p limit C Args ltac:(lia) Check Room) as(wit & F0 & F1 & Bound).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) outer_check eq_refl s a _ C Check) as Data.
assert(G:globals a=globals s) by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch)) by(rewrite G;exact Sc).
assert(Pa:has_word a(strlit "p")p) by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "p") outer_check eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached Qz15.entry_call start outer_bindings a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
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
split;[exact Pe|];split;[exact O|];split;[apply bind_same|split;[exact Bound|exact(f_equal fst Data)]].
Qed.

Import Qz98 Qz614 Qzc4 Qz9c.
Theorem coordinate_words {F}(start s t:state 64 F) p wit si ret:
reached Qz15.entry_call start request_coordinates s ->code s=guest_table ->has_word s(strlit "p")p ->
has_word s(strlit "si")si ->has_word s(strlit "o_npr")(n2w 16) ->has_word s(strlit "o_wit")wit ->
evaluate(request_coordinates,s)=(Some(panSem.Return ret),t) ->
exists u last,reached Qz15.entry_call start request_payload_declarations u /\
evaluate(request_payload_declarations,u)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last /\globals u=globals s /\
has_word u(strlit "si")si /\has_word u(strlit "np")(p+n2w 16)%w /\has_word u(strlit "nlen")(wit-n2w 16)%w /\memory u=memory s /\44<=w2n(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(declared_data_view _ _ _ _ _ _ _ _ _ Site E) as(v & last & A & R & Run & M1).
cbn [eval extra.OPT_MMAP] in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v) in A;rewrite(proj1 WORD_ADD_0) in A;injection A as <-.
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R Run) as(n & last2 & B & R2 & Run2 & M2).
lazymatch type of B with eval ?st _=_=>set(en:=st) in * end.
assert(Oe:has_word en(strlit "o_npr")(n2w 16)) by(apply bind_other;[discriminate|exact O]).
assert(We:has_word en(strlit "o_wit")wit) by(apply bind_other;[discriminate|exact W]).
cbn [eval extra.OPT_MMAP] in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n) in B;injection B as <-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st) in * end.
destruct(returning_sequence request_minimum request_payload_declarations bound last2 ret eq_refl Run2) as(u & Gate & Tail).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) request_minimum eq_refl bound u None C Gate) as D.
assert(K:forall key w,has_word bound key w ->has_word u key w) by(intros key w;unfold has_word;rewrite(Qz8e.framed_sound key request_minimum eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
assert(EnLen:has_word bound(strlit "nlen")(wit-n2w 16)%w) by apply bind_same.
destruct(passed_ssz_guard_state bound u _ _ C Gate) as(Test & Same).
destruct(cmp_lower_false _ _ _ Test) as(x & y & X & Y & Enough).
change(has_word bound(strlit "nlen")x) in X;unfold has_word in X,EnLen;rewrite EnLen in X;injection X as <-;injection Y as <-.
split;[|split;[|split;[|split;[exact(f_equal fst D)|exact Enough]]]];apply K;unfold bound,en;repeat first[apply bind_same|apply bind_other;[discriminate|]|assumption].
Qed.
Theorem allocated_request_words {F}(start s t:state 64 F) scratch p wit si ret:
mapped start ->reached Qz15.entry_call start input_record_allocation s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->heap_ptr_at s si ->
has_word s(strlit "p")p ->has_word s(strlit "o_npr")(n2w 16) ->has_word s(strlit "o_wit")wit ->
w2n scratch+40<=w2n si ->w2n si<=w2n heap_limit ->evaluate(input_record_allocation,s)=(Some(panSem.Return ret),t) ->
exists b last,reached Qz15.entry_call start request_payload_declarations b /\evaluate(request_payload_declarations,b)=(Some(panSem.Return ret),last) /\
memory_globals t=memory_globals last /\globals b=globals s |+ (strlit "heap_ptr",ValWord(heap_next si(n2w 96))) /\
w2n si+96<=w2n(heap_next si(n2w 96)) /\w2n(heap_next si(n2w 96))<=w2n heap_limit /\has_word b(strlit "si")si /\
has_word b(strlit "np")(p+n2w 16)%w /\has_word b(strlit "nlen")(wit-n2w 16)%w /\44<=w2n(wit-n2w 16)%w /\
(forall addr,w2n addr<w2n si ->memory b addr=memory s addr).
Proof.
intros M R Sc H P O W Low Fit E;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Alloc & _ & Cont & Body & ->).
injection Args as <-;unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 96) val C eq_refl Alloc) as(h & Ptr & Room & Limit & -> & Mem & G) end.
change(heap_ptr_at s h) in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-;specialize(Room Fit).
change(w2n si+96<=w2n(heap_next si(n2w 96))) in Room.
destruct(return_after_store _ _ _ _ _ _ Body) as(a & Put & Tail);destruct(store_keeps_bindings _ _ _ _ Put) as(La & Ga).
assert(Ra:reached Qz15.entry_call start request_coordinates a) by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->has_word s key w ->has_word a key w) by(intros key w Ne V;unfold has_word;rewrite La;apply bind_other;[congruence|exact V]).
assert(Si:has_word a(strlit "si")si) by(unfold has_word;rewrite La;apply bind_same).
destruct(coordinate_words start a last p wit si ret Ra (proj1(path_mapped _ _ _ _ M Ra))
(Keep (strlit "p") _ ltac:(discriminate) P) Si (Keep (strlit "o_npr") _ ltac:(discriminate) O) (Keep (strlit "o_wit") _ ltac:(discriminate) W) Tail)
as(b & done_ & Rb & Run & MemLast & Gb & Sb & Np & Len & Same & Min).
assert(Globals:globals b=globals s |+ (strlit "heap_ptr",ValWord(heap_next si(n2w 96)))) by(rewrite Gb,Ga;exact G).
exists b,done_;split;[exact Rb|];split;[exact Run|];split;[exact MemLast|];split;[exact Globals|];split;[exact Room|];split;[exact Limit|];split;[exact Sb|];split;[exact Np|];split;[exact Len|];split;[exact Min|].
lazymatch type of Put with evaluate(_,?bound)=_=>pose proof(increment_eval bound (strlit "si") si (n2w 88) ltac:(apply bind_same)) as Dest;destruct(stored_value _ _ _ _ Put) as(v & Read);destruct(op_returns_word _ _ _ _ Read) as(word & ->);destruct(stored_word bound a _ _ _ _ Dest Read Put) as(_ & _ & Other) end.
intros addr Small;rewrite Same,Other by(intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by(change(w2n heap_limit) with 2952790016 in Fit;change(dimword 64) with 18446744073709551616;lia);lia);exact(f_equal(fun m=>m addr) Mem).
Qed.
End Qz659.

Module Qz65a.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz610 Qza1 Qz627 Qz626 Qz628 Qz1d1 Qzd6 Qzc7 Qz99 Qz8a.
Import Qzb0 Qz638 Qz611 Qz612 Qz2ef Qz2c1 Qz163 Qz61d Qz9b Qz9d Qz1a0.
Import Qz2c0 Qz12c Qz613 Qz60e Qz60c Qz1dd Qz96 Qz202 Qz604 Qz603.
Import Qzb1 Qz614.
Import Qz639 Qz11d Qz11c Qzc4 Qz98 Qz9c.
Import GasLimit.
Import Qz2e3 Qz60f Qz60d Qz603.
Theorem checked_payload_start {F} input (start s t:state 64 F) scratch np len (limit:word 64) ret:
mapped start ->reached Qz15.entry_call start request_payload_declarations s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word s(strlit "np")np ->has_word s(strlit "nlen")len ->
w2n scratch+16<dimword 64 ->w2n np+w2n len<=w2n limit ->
input_window s np input (request_start input) 4 ->
evaluate(request_payload_declarations,s)=(Some(panSem.Return ret),t) ->
payload_start input=request_start input+44.
Proof.
intros M Site Sc Np Len Gap Room Bytes E.
destruct(declared_data_view _ _ _ _ _ _ _ _ _ Site E) as(v0 & t0 & V0 & R0 & E0 & _).
pose proof(eval_offset s (strlit "np") np input (request_start input) Np Bytes) as First.
change(eval s(offset_expression(strlit "np"))=Some v0) in V0;rewrite First in V0;injection V0 as <-.
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R0 E0) as(v1 & t1 & V1 & R1 & E1 & _);destruct(op_returns_word _ _ _ _ V1) as(hi & ->).
destruct(declared_data_view _ _ _ _ _ _ _ _ _ R1 E1) as(v2 & t2 & V2 & R2 & E2 & _);destruct(op_returns_word _ _ _ _ V2) as(rq & ->).
lazymatch type of E2 with evaluate(_,?en)=_=>set(b:=en) in * end.
destruct(checked_prefix_path _ _ _ _ payload_after_offset_check _ _ _ _ _ R2 E2) as(after & last & Path & At & Slots & Run).
destruct(before_mark_state _ _ _ _ _ Path) as(pre & Cut & Data).
pose proof(proj1(path_mapped _ _ _ _ M R2)) as C.
destruct(checked_request_payload b pre scratch (n2w(le32 input(request_start input))) hi rq len np limit C Sc
ltac:(unfold b;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
ltac:(unfold b;apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_same)
ltac:(unfold b;repeat (apply bind_other;[discriminate|]);exact Len) Gap Room Cut) as(Eq & _).
apply(f_equal w2n) in Eq;rewrite w2n_n2w,N.mod_small in Eq by(pose proof(le32_bound input(request_start input));change(le32 input(request_start input)<18446744073709551616);lia).
change(w2n(n2w 44:word 64)) with 44 in Eq;rewrite payload_start_eq,Eq;reflexivity.
Qed.
End Qz65a.

Module Qz65b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb Qz96 Qzb0 Qzc0 Qz8a Qz1d1 Qzd6 Qz9d Qz1d5 Qz9c Qz197 Qz8e Qz1ba Qzc4 Qz605 Qz618.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition payload_suffix_frame low(p:prog 64):=forall F(s t:state 64 F) pl wd ret,
has_word s(strlit "pl")pl ->has_word s(strlit "nwd")wd ->w2n pl+136<dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\globals t=globals s /\
forall a,w2n a<w2n pl+low \/ w2n pl+136<=w2n a ->memory t a=memory s a.
Lemma payload_suffix_return low:payload_suffix_frame low(panLang.Return(loc "pl")).
Proof. intros F s t pl wd ret P W Fit E;rewrite evaluate_eqn in E;cbn [loc evaluate_body eval] in E;rewrite P in E;
destruct(_<=?_) in E;[injection E as <- <-;auto|discriminate]. Qed.
Definition payload_scalar(e:exp 64):=forall F(s:state 64 F) wd v,has_word s(strlit "nwd")wd ->eval s e=Some v ->exists w,v=Val w.
Lemma payload_scalar_op op args:payload_scalar(Op op args).
Proof. intros F s wd v W V;destruct(op_returns_word _ _ _ _ V) as(w & ->);eexists;reflexivity. Qed.
Lemma payload_scalar_withdrawals:payload_scalar(loc "nwd").
Proof. intros F s wd v W V;change(FLOOKUP(locals s)(strlit "nwd")=Some v) in V;rewrite W in V;injection V as <-;eexists;reflexivity. Qed.
Lemma payload_suffix_store low off e q:low<=off<136 ->payload_scalar e ->payload_suffix_frame low q ->
payload_suffix_frame low(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)q).
Proof.
intros Range Scalar Tail F s t pl wd ret P W Fit E;destruct(return_after_store _ _ _ _ _ _ E) as(u & Put & Run).
destruct(store_keeps_bindings _ _ _ _ Put) as(Loc & Gl);destruct(stored_value _ _ _ _ Put) as(v & V);destruct(Scalar F s wd v W V) as(x & ->).
destruct(Tail F u t pl wd ret ltac:(unfold has_word;rewrite Loc;exact P) ltac:(unfold has_word;rewrite Loc;exact W) Fit Run) as(Out & G & Keep).
split;[exact Out|];split;[congruence|];intros a Apart;rewrite Keep by exact Apart.
apply(store_scalar_other s u _ _ _ x (increment_eval _ _ _ _ P) V Put);intro Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia.
Qed.
Definition payload_header_suffix:=match after_fixed_count with Seq _ (Seq _ (Seq _ (Seq _ q)))=>q|_=>panLang.Skip end.
Theorem installed_header_suffix:payload_suffix_frame 80 payload_header_suffix.
Proof. repeat first[apply payload_suffix_store;[lia|apply payload_scalar_op|]|apply payload_suffix_return]. Qed.
Theorem installed_withdrawal_suffix:payload_suffix_frame 48 after_fixed_count.
Proof. repeat first[apply payload_suffix_store;[lia|first[apply payload_scalar_op|apply payload_scalar_withdrawals]|]|apply payload_suffix_return]. Qed.
End Qz65b.

Module Qz65c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Theorem installed_decoder_beneficiary input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call (set_clock k s0) input_call s ->evaluate(input_call,s)=(None,t) ->
exists base,heap_ptr_at s base /\
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
has_word t(strlit "si")si /\memory t si=panSem.Word(heap_next si(n2w 96)) /\
memory t(heap_next si(n2w 96))=panSem.Word(base+n2w 62)%w /\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros D At Run;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(Qz45f.declaration_base _ _ _ D).
destruct(decoder_workspace_reached start s input_call M Base (initial_ssz_offset_literal _ _ D) eq_refl At) as(scratch & Sc & base & Hp & Low & Fit).
destruct(source_decoder_heap start s input_call M Base eq_refl At) as(hp & Ptr & _ & _ & Align).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(reach_first _ _ _ _ At) as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>exact(main_observes_host HostMemory en s M Tail) end. }
assert(O:panSem.ffi s=sourceFfi input) by(exact(eq_trans Ffi(entry_ffi_decls _ _ _ D))).
exists base;split;[exact Hp|].
exact(main_decoded_beneficiary input start s t base scratch M At Hp Sc Low Fit Align ltac:(rewrite O;reflexivity) ltac:(rewrite O;reflexivity)
(eq_trans(reached_shared_addresses _ _ _ _ At)(entry_shared_decls guestAst _ s0 D)) Run).
Qed.
End Qz65c.

Module Qz65d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60d Qz623 Qz61d Qz61c.
Import Qz612 Qz619 Qz624.
Definition ensures_frontier (floor:word 64->N)(p:prog 64):=forall F(s t:state 64 F) hp ret,
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
allocated_through(floor hp)(globals t).
Lemma unchanged_heap_prefix mark p target floor:prefix_target mark [] p=Some target ->
call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")5)(before_mark mark p)=true ->
ensures_frontier floor target ->ensures_frontier floor p.
Proof.
intros Found Clean Quot F s t hp ret M H Fit E;destruct(checked_prefix_path _ _ _ _ Found _ _ _ _ _ (reached_root p s) E) as(b & last & Path & At & _ & Run).
destruct(before_mark_state _ _ _ _ _ Path) as(u & Cut & Data).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite <-(f_equal snd Data:globals u=globals b),(full_globals_sound _ _ (preserves_key_sound _ 5) _ Clean s u _ (proj1 M) Cut);exact H).
pose proof(Quot F b last hp ret (path_mapped _ _ _ _ M At) Hb Fit Run) as Floor.
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Run) as(v & Run2 & Out);rewrite E in Run2;injection Run2 as <-;rewrite(f_equal snd Out:globals t=globals last);exact Floor.
Qed.
Definition record_after_alloc:=match input_record_allocation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma binding_keeps_payload_end:ensures_frontier (fun hp=>w2n hp+136) input_payload_binding.
Proof.
intros F s t hp ret M H Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & last & Args & Look & Call & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_payload,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(payload_return_floor en z hp val M H Fit Call) as Floor;pose proof(mapped_preserved _ _ _ _ Call (M:mapped en)) as Mz end.
lazymatch type of Tail with evaluate(_,?en)=_=>exact(credit_check_sound _ (unrelated_heap_floor _) _ (decoder_heap_sound _) (Seq install_payload input_fields) eq_refl en last _ Mz Floor Tail Logic.I) end.
Qed.
Lemma record_body_keeps_payload_end:ensures_frontier (fun hp=>w2n hp+136) record_after_alloc.
Proof. eapply(unchanged_heap_prefix (binding_name "pl") record_after_alloc input_payload_binding);[reflexivity|vm_compute;reflexivity|exact binding_keeps_payload_end]. Qed.
Definition input_heap_floor (hp:word 64):=w2n(heap_next hp(n2w 96))+136.
Lemma input_alloc_keeps_payload_end:ensures_frontier input_heap_floor input_record_allocation.
Proof.
intros F s t hp ret M H Fit E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & last & Args & Look & Call & Tail & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls sh|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 96) val (proj1 M) eq_refl Call) as(p & Ptr & _ & Cap & -> & _ & G);pose proof(mapped_preserved _ _ _ _ Call (M:mapped en)) as Mz end.
change(heap_ptr_at s p) in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Hz:heap_ptr_at z(heap_next hp(n2w 96))) by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(_,?en)=_=>exact(record_body_keeps_payload_end F en last (heap_next hp(n2w 96)) ret Mz Hz Cap Tail) end.
Qed.
Theorem stateless_decoder_reservation:ensures_frontier input_heap_floor(function_body guestFn_decode_stateless_input).
Proof. apply(unchanged_heap_prefix (binding_name "si") _ input_record_allocation);[reflexivity|vm_compute;reflexivity|exact input_alloc_keeps_payload_end]. Qed.
End Qz65d.

Module Qz65e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz65d Qz619 Qz270.
Lemma returning_tail_globals {F}(s t:state 64 F) f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\globals t=globals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|discriminate E].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r|]u] eqn:Run;try destruct r;try discriminate E.
destruct(negb _) in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.
Import Qze2.
Definition decoded_object_end (si:word 64):=N.max (w2n si+96) (input_heap_floor si).
Theorem host_blob_reservation input (start s t:state 64 HostMemory) base ret:
mapped start ->reached Qz15.entry_call start host_blob_binding s ->heap_ptr_at s base ->
w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(host_blob_binding,s)=(Some(panSem.Return ret),t) ->
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in
allocated_through(decoded_object_end si)(globals t).
Proof.
intros M R Hp Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R)) as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ R E) as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "input_blob")=Some([],(blob,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(input_reservation input base en z val C Hp Fit Al Oracle Host Dom Call) as(-> & Size & Hnew & Space & Limit & Snew) end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Cb:code b=guest_table) by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_globals _ _ _ _ _ Body) as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))]) by(exact(f_equal (fun a=>match a with Some v=>v|None=>[] end)(eq_sym Args2))).
subst args.
assert(Enter:Qz1d0.entry_call b (strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")] pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached Qz15.entry_call start pc2 (set_locals ls2(dec_clock b))) by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP guest_table(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_decode_stateless_input,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
change(allocated_through (decoded_object_end(heap_next base(n2w(LENGTH input)+n2w 8)%w)) (globals last));rewrite Mem.
lazymatch type of Run with evaluate(_,?entry)=_=>pose proof(stateless_decoder_reservation HostMemory entry end_ _ ret (path_mapped _ _ _ _ M EndR) Hnew Limit Run) as Floor end.
set(si:=heap_next base(n2w(LENGTH input)+n2w 8)%w) in *.
destruct Floor as(hp & Ptr & Lo & Hi);exists hp;split;[exact Ptr|];split;[|exact Hi].
unfold decoded_object_end;apply N.max_lub;[|exact Lo].
pose proof(rounded_heap_interval si 96 ltac:(change(w2n si<=2952790016) in Limit;change(dimword 64) with 18446744073709551616;lia)) as Room.
unfold input_heap_floor in Lo;lia.
Qed.
End Qz65e.

Module Qz65f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65e Qz65d Qz619 Qz270.
Theorem host_decoder_reservation input (start s t:state 64 HostMemory) base ret:
mapped start ->reached Qz15.entry_call start (function_body guestFn_decode_host_input) s ->heap_ptr_at s base ->
w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((function_body guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
allocated_through(decoded_object_end(heap_next base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros M R Hp Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R) as Ms.
destruct(returning_sequence pre_call host_blob_binding s t ret eq_refl E) as(a & Pre & Tail).
assert(Ra:reached Qz15.entry_call start host_blob_binding a) by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(host_precheck_input (guestHostMemory input) s a Ms (conj Oracle Host) Pre) as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre) as(_ & Shared & _).
exact(host_blob_reservation input start a t base ret M Ra ltac:(unfold heap_ptr_at;rewrite(host_precheck_globals s a _ (proj1 Ms) Pre);exact Hp) Fit Align Oa Ha (eq_trans Shared Dom) Tail).
Qed.
Theorem main_decoder_reservation input(start s t:state 64 HostMemory)base:
mapped start ->reached Qz15.entry_call start input_call s ->heap_ptr_at s base ->
w2n base<=w2n heap_limit ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(input_call,s)=(None,t) ->
allocated_through(decoded_object_end(heap_next base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros M Site Hp Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site)) as C.
unfold input_call in E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E.
destruct(lookup_code _ _ _) as[[pc [ls sh]]|] eqn:L;[|discriminate E].
destruct(clock s=?0) eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_)) as[[exit|]u] eqn:Run;[destruct exit|];try lazymatch type of E with (Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:Qz1d0.entry_call s (strlit "decode_host_input") [] pc ls sh) by(exists [];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached Qz15.entry_call start pc en) by(eapply reached_child;[exact Site|eapply called_run;exact Entry]) end.
rewrite C in L;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ host_decode_decl L) as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(host_decoder_reservation input start en u base rv M At Hp Fit Al O H Dom Run) as Floor end.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
exact Floor.
- destruct(bool_decide _) in E;[|discriminate E];destruct(FLOOKUP _ _) in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(ends_path_sound decode_handler);[reflexivity|exact E].
Qed.
Theorem installed_decoder_reservation input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz15.entry_call (set_clock k s0) input_call s ->evaluate(input_call,s)=(None,t) ->
exists base,heap_ptr_at s base /\
allocated_through(decoded_object_end(heap_next base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros D At Run;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase) by exact(Qz45f.declaration_base _ _ _ D).
destruct(decoder_workspace_reached start s input_call M Base (initial_ssz_offset_literal _ _ D) eq_refl At) as(scratch & Sc & base & Hp & Low & Fit).
destruct(source_decoder_heap start s input_call M Base eq_refl At) as(hp & Ptr & _ & _ & Align).
unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(reach_first _ _ _ _ At) as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?en _ _=>exact(main_observes_host HostMemory en s M Tail) end. }
assert(O:panSem.ffi s=sourceFfi input) by(exact(eq_trans Ffi(entry_ffi_decls _ _ _ D))).
exists base;split;[exact Hp|].
exact(main_decoder_reservation input start s t base M At Hp Fit Align ltac:(rewrite O;reflexivity) ltac:(rewrite O;reflexivity)
(eq_trans(reached_shared_addresses _ _ _ _ At)(entry_shared_decls guestAst _ s0 D)) Run).
Qed.
End Qz65f.

Module Qz660.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz619.
Import Qz631 Qz632.
Definition length_workspace {F}(s:state 64 F):=exists scratch,
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\allocated_through(w2n scratch+32)(globals s).
Lemma length_allocations_keep_chunk:forallb(entry_ok(strlit "ssz_len_chunk")ssz_allocation_allow)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma initial_length_chunk {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->
FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)).
Proof. intro E;refine(installed_literal _ guestAst s t None _ E _ _);[intros w Bad;discriminate Bad|vm_compute;reflexivity]. Qed.
Theorem initialized_length_workspace {F}(s t:state 64 F) ret:mapped s ->length_workspace s ->
evaluate(function_body guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->length_workspace t.
Proof.
intros M (old & S & hp & H & Gap & Fit) E.
change(evaluate(Seq ssz_initial_guard (Seq(allocate_global_bytes(strlit "ssz_len_chunk")32)(Seq(allocate_global_bytes(strlit "ssz_offs")64)ssz_after_offsets)),s)=(Some(panSem.Return ret),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(ssz_initial_guard,s)) as[r a] eqn:Guard in E.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2) ssz_initial_guard eq_refl s a r (proj1 M) Guard) as Data.
destruct r as[r|] in E,Guard,Data.
{ injection E as _ <-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(mapped_preserved _ _ _ _ Guard M) as Ma;destruct(returning_sequence(allocate_global_bytes(strlit "ssz_len_chunk")32) _ a t ret eq_refl E) as(b & First & E1).
destruct(allocate_global_layout a b _ 32 hp (proj1 Ma) ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H) Fit eq_refl First) as(Room1 & Hi1 & _ & G1).
pose proof(mapped_preserved _ _ _ _ First Ma) as Mb.
set(tail:=Seq(allocate_global_bytes(strlit "ssz_offs")64)ssz_after_offsets) in E1.
assert(Floor:allocated_through(w2n hp+32)(globals b)) by(exists(heap_next hp(n2w 32));split;[rewrite G1,!FLOOKUP_UPDATE;reflexivity|lia]).
exists hp;split.
- rewrite(run_keeps_key _ _ length_allocations_keep_chunk (tail,b) (proj1 Mb) eq_refl _ _ E1);change(FLOOKUP(globals b)(strlit "ssz_len_chunk")=Some(ValWord hp));rewrite G1,FLOOKUP_UPDATE;reflexivity.
- exact(credit_check_sound _ (unrelated_heap_floor _) allocator_only (allocator_heap_floor _) tail eq_refl b t _ Mb Floor E1 Logic.I).
Qed.
End Qz660.

Module Qz661.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462.
Import Qz5f0 Qz1e2 Qz432 Qz428 Qz5d7 Qz5d6.
Import Qz631 Qz632 Qz633 Qz350 Qz14.
Import Qz634 Qz660.
Example length_path_checks:
forallb(entry_ok(strlit "ssz_len_chunk")before_ssz_calls)(functions guestAst)=true /\
forallb(entry_ok(strlit "ssz_len_chunk")after_ssz_calls)(functions guestAst)=true /\
keeps_key(strlit "ssz_len_chunk")after_ssz_calls after_ssz_startup=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem decoder_length_workspace {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->
decode_mark p=true ->reached Qz15.entry_call s p u ->length_workspace u.
Proof.
intros M Base Initial Mark Path;destruct(reach_first _ _ _ _ Path) as[(<- & <-)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_decode first_initializer _ entry u p C eq_refl Mark Tail) as(a & Mem & T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem) C) as Ca.
destruct(skip_before_decode sha_start _ a u p Ca eq_refl Mark T1) as(b & Sha & T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha) Ca) as Cb.
destruct(skip_before_decode sponge_start _ b u p Cb eq_refl Mark T2) as(c & Sponge & T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge) Cb) as Cc.
destruct(skip_before_decode ssz_start after_ssz_startup c u p Cc eq_refl Mark T3) as(d & SSZ & T4).
destruct workspace_path_checks as(_ & _ & _ & _ & Ex & NoInit & Marks & Pure);destruct length_path_checks as(Pre & Post & PostSafe).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0))).
{ pose proof(run_keeps_key _ _ Pre (sponge_start,b) Cb eq_refl _ _ Sponge) as Z3.
pose proof(run_keeps_key _ _ Pre (sha_start,a) Ca eq_refl _ _ Sha) as Z2.
pose proof(run_keeps_key _ _ Pre (first_initializer,entry) C eq_refl _ _ Mem) as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as(hp & Hp & Lo & Hi).
assert(Old:length_workspace c) by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n heap_limit);change(2701132496<=w2n hp) in Lo;lia]]).
destruct(ordinary_call_exit _ _ _ _ _ SSZ Logic.I) as(vs2 & pc & ls2 & sh2 & rv & z & Args2 & Look & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "ssz_init")=Some([],(function_body guestFn_ssz_init,One))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cc Fn Look) as ->.
assert(Mc:mapped c) by(exact(mapped_preserved _ _ _ _ Sponge (mapped_preserved _ _ _ _ Sha (mapped_preserved _ _ _ _ Mem M)))).
destruct(initialized_length_workspace (set_locals ls2(dec_clock c)) z rv Mc Old Run) as(scratch & Sc & Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run) Cc) as Cz.
set(d:=set_locals(locals c)z) in T4.
exists scratch;split;[rewrite(proj2(reached_keeps_key _ _ Post after_ssz_startup d p u Cz PostSafe T4));exact Sc|].
refine(runtime_heap_floor after_ssz_startup d (w2n scratch+32) Cz _ decode_mark Ex Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) after_ssz_startup d q y Cz NoInit Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End Qz661.

Module Qz662.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Definition padded_chunk (len:exp 64):prog 64:=
Seq(discard "memzero"[loc "out";panLang.Const(n2w 32)])
(Seq(discard "memcpy"[loc "out";loc "p";len])(panLang.Return(panLang.Const(n2w 0)))).
Lemma padded_chunk_frame {F}(s t:state 64 F) len n dst ret:
code s=guest_table ->has_word s(strlit "out")dst ->n<=32 ->w2n dst+32<=dimword 64 ->
(forall u:state 64 F,locals u=locals s ->eval u len=Some(ValWord(n2w n))) ->
evaluate(padded_chunk len,s)=(Some(panSem.Return ret),t) ->unchanged_around_bytes s t(w2n dst)32.
Proof.
intros C Out Small Fit Len E;unfold padded_chunk in E.
destruct(returning_sequence (discard "memzero"[loc "out";panLang.Const(n2w 32)]) _ _ _ _ eq_refl E) as(u & Clear & Tail).
destruct(returning_sequence (discard "memcpy"[loc "out";loc "p";len]) _ _ _ _ eq_refl Tail) as(z & Copy & Ret).
rewrite(return_zero_state _ _ _ Ret).
destruct(dynamic_clear_range s u (loc "out") (panLang.Const(n2w 32)) dst 32 C Out eq_refl ltac:(vm_compute;reflexivity) Fit Clear) as(L & _ & W).
assert(O:has_word u(strlit "out")dst) by(unfold has_word;rewrite L;exact Out).
pose proof(Qz422.copy_call_range u z (loc "out") (loc "p") len dst n (eq_trans(evaluate_code_invariant _ _ _ _ Clear)C) O (Len u L)
ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Copy) as W2.
intros a Sep;change(memory z a=memory s a);rewrite(W2 a) by lia;exact(W a Sep).
Qed.
Theorem htr_u64_output {F}(s t:state 64 F) dst ret:
code s=guest_table ->has_word s(strlit "out")dst ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_htr_u64_at,s)=(Some(panSem.Return ret),t) ->unchanged_around_bytes s t(w2n dst)32.
Proof. intros C O Fit E;exact(padded_chunk_frame s t (panLang.Const(n2w 8)) 8 dst ret C O ltac:(lia) Fit (fun _ _=>eq_refl) E). Qed.
End Qz662.

Module Qz663.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Fixpoint byte_output_check key width (p:prog 64):bool:=match p with
|Dec k _ _ b=>bool_decide(k<>key) && byte_output_check key width b
|Assign Local k _=>bool_decide(k<>key)
|Seq a b=>byte_output_check key width a && byte_output_check key width b
|StoreByte a _=>match fixed_offset key a with Some off=>off <? width|None=>false end
|panLang.Return _=>true|_=>false end.
Lemma byte_output_sound {F} key width p:byte_output_check key width p=true ->
forall(s t:state 64 F) out r a,has_word s key out ->w2n out+width<=dimword 64 ->
(w2n a+8<=w2n out \/w2n out+width<=w2n a) ->evaluate(p,s)=(r,t) ->
memory t a=memory s a /\(r=None ->has_word t key out).
Proof.
induction p;cbn [byte_output_check];intro Ch;try discriminate Ch;intros st t out r a K Room Sep E;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
- apply andb_true_iff in Ch as(D & Ch);apply bool_decide_spec in D.
destruct(eval st e) as[val|] eqn:V;[|injection E as <- <-;auto];destruct(bool_decide _) eqn:Sh;[|injection E as <- <-;auto].
destruct(evaluate(p,_)) as[o u] eqn:Run;injection E as <- <-.
assert(B:has_word(set_var m val st)key out) by(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K).
destruct(IHp Ch _ _ out o a B Room Sep Run) as(M & W).
split;[exact M|intro Normal;specialize(W Normal);change(FLOOKUP(res_var(locals u)(m,FLOOKUP(locals st)m))key=Some(ValWord out));rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence || exact W].
- destruct v;try discriminate Ch;apply bool_decide_spec in Ch.
destruct(eval st e) as[val|];[destruct(is_valid_value _ _ _ _)|];injection E as <- <-;split;try reflexivity;try solve[auto];intro Done.
unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact K.
- destruct(fixed_offset key e) as[off|] eqn:A;[|discriminate Ch];apply N.ltb_lt in Ch.
rewrite(fixed_address _ _ _ _ _ A K) in E;destruct(eval st e0) as[[[w]| | ]|];try solve[injection E as <- <-;auto].
cbn [ValWord] in E;unfold mem_store_byte in E;destruct(memory st(byte_align _));destruct(classical_dec _);injection E as <- <-;split;try solve[auto];try reflexivity.
cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as[Eq|];[|reflexivity].
exfalso;subst a;unfold byte_align in Sep;rewrite w2n_align,frame_slot_offset in Sep by lia;change((w2n out+off)/8*8+8<=w2n out \/ w2n out+width<=(w2n out+off)/8*8) in Sep;lia.
- apply andb_true_iff in Ch as(A & B);destruct(evaluate(p1,st)) as[o u] eqn:P.
destruct(IHp1 A _ _ _ o a K Room Sep P) as(M & W);destruct o;[injection E as <- <-;auto|].
destruct(IHp2 B _ _ _ r a (W eq_refl) Room Sep E) as(N & H);split;[congruence|exact H].
- destruct(eval st e);[destruct(_<=?_)|];injection E as <- <-;split;try reflexivity;congruence.
Qed.
Example sha_pair_output_check:byte_output_check(strlit "out")32(function_body guestFn_sha256_pair)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem sha_pair_frame {F}(s t:state 64 F) out r:
has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_sha256_pair,s)=(r,t) ->unchanged_around_bytes s t(w2n out)32.
Proof. intros O Room E a Sep;exact(proj1(byte_output_sound _ _ _ sha_pair_output_check s t out r a O Room Sep E)). Qed.
End Qz663.

Module Qz664.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Import Qz662 Qz663.
Definition chunk_guard:=Cmp NotLower (panLang.Const(n2w 32))(loc "n").
Definition long_vector:=match function_body guestFn_htr_bytes_vector with Seq _ q=>q|_=>panLang.Skip end.
Lemma short_vector_output {F}(s t:state 64 F) n out ret:
code s=guest_table ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<=32 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_bytes_vector,s)=(Some(panSem.Return ret),t) ->unchanged_around_bytes s t(w2n out)32.
Proof.
intros C O Nw Small Room E.
change(evaluate(Seq(If chunk_guard(padded_chunk(loc "n"))panLang.Skip)long_vector,s)=(Some(panSem.Return ret),t)) in E.
assert(Test:eval s chunk_guard=Some(ValWord(n2w 1))).
{ cbn [chunk_guard eval loc];rewrite Nw;cbn [ValWord word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 32:word 64)) with 32;rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
assert(B:(32 <? n)=false) by(apply N.ltb_ge;lia);rewrite B;reflexivity. }
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;
cbn [evaluate_body] in E;rewrite Test in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
destruct(evaluate(padded_chunk(loc "n"),s)) as[[r|]u] eqn:P;[injection E as -> <-|exfalso;exact(ends_path_sound (padded_chunk(loc "n")) eq_refl s u P)].
refine(padded_chunk_frame s u (loc "n") n out ret C O Small Room _ P).
intros x L;change(has_word x(strlit "n")(n2w n));unfold has_word;rewrite L;exact Nw.
Qed.
Lemma sha_pair_call_frame {F}(s t:state 64 F) lhs rhs dst out:
code s=guest_table ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard "sha256_pair"[lhs;rhs;dst],s)=(None,t) ->unchanged_around_bytes s t(w2n out)32.
Proof.
intros C O Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O in Args;destruct(eval s lhs), (eval s rhs);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "sha256_pair")=Some([(strlit "input_a",One);(strlit "input_b",One);(strlit "out",One)],(function_body guestFn_sha256_pair,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>refine(sha_pair_frame st z out _ _ Room Run) end.
unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz664.

Module Qz665.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Import asm.
Import Qz662 Qz663.
Definition scalar_writer f dst value:prog 64:=panLang.Call(Some(None,None)) f [dst;value].
Definition write_range (key:mlstring)(width:N)(p:prog 64):=forall F(s t:state 64 F) dst ret,
code s=guest_table ->has_word s key dst ->w2n dst+width<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->unchanged_around_bytes s t(w2n dst)width.
Lemma scalar_writer_range f key param width body:
FLOOKUP guest_table f=Some([(key,One);(param,One)],(body,One)) ->key<>param ->write_range key width body ->
forall F(s t:state 64 F) dst value base,code s=guest_table ->eval s dst=Some(ValWord base) ->
w2n base+width<=dimword 64 ->evaluate(scalar_writer f dst value,s)=(None,t) ->
locals t=locals s /\unchanged_around_bytes s t(w2n base)width.
Proof.
intros Fn Dist Writer F s t dst value base C D Room E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & ret & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite D in Args;destruct(eval s value);[injection Args as <-|discriminate Args].
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|];lazymatch type of Run with evaluate(_,?en)=_=>refine(Writer F en z base ret C _ Room Run) end.
unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn [List.rev List.app ALOOKUP];destruct(decide _);[congruence|];destruct(decide _);congruence.
Qed.
Lemma st_le32_range:write_range(strlit "p")4(function_body guestFn_st_le32).
Proof.
intros F s t base ret C D Room E a Sep;apply(proj1(byte_output_sound (strlit "p") 4 (function_body guestFn_st_le32)
ltac:(vm_compute;reflexivity) s t base _ a D Room Sep E)).
Qed.
Definition little_word dst value:=scalar_writer(strlit "st_le32")dst value.
Example little_word_decl:FLOOKUP guest_table(strlit "st_le32")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_le32,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem st_le64_range:write_range(strlit "p")8(function_body guestFn_st_le64).
Proof.
intros F s t base ret C D Room E.
lazymatch type of E with evaluate(_,s)=_=>change(evaluate(Seq(little_word(loc "p")(loc "v"))
(Seq(little_word(increment(strlit "p")(n2w 4))(panLang.Shift ast.Lsr(loc "v")(panLang.Const(n2w 32))))
(panLang.Return(panLang.Const(n2w 0)))),s)=(Some(panSem.Return ret),t)) in E end.
destruct(returning_sequence (little_word _ _) _ _ _ _ eq_refl E) as(u & Lo & Tail).
destruct(returning_sequence (little_word _ _) _ _ _ _ eq_refl Tail) as(z & Hi & Ret).
pose proof(scalar_writer_range _ _ _ _ _ little_word_decl ltac:(discriminate) st_le32_range) as W.
destruct(W F s u (loc "p") _ base C D ltac:(lia) Lo) as(L & Low).
assert(P:has_word u(strlit "p")base) by(unfold has_word;rewrite L;exact D).
assert(Plus:w2n(base+n2w 4)%w=w2n base+4) by(apply frame_slot_offset;lia).
destruct(W F u z (increment(strlit "p")(n2w 4)) _ (base+n2w 4)%w (eq_trans(evaluate_code_invariant _ _ _ _ Lo)C) (increment_eval _ _ _ _ P)
ltac:(rewrite Plus;lia) Hi) as(_ & High).
rewrite(return_zero_state _ _ _ Ret);intros a Sep;change(memory z a=memory s a);rewrite(High a) by(rewrite Plus;lia);apply Low;lia.
Qed.
End Qz665.

Module Qz666.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Import Qz662 Qz663.
Import Qz664 Qz665.
Definition length_chunk:exp 64:=Var Global(strlit "ssz_len_chunk").
Definition clear_length:=dynamic_clear length_chunk(panLang.Const(n2w 32)).
Definition store_length:=scalar_writer(strlit "st_le64")length_chunk(loc "len").
Definition hash_length:=discard "sha256_pair"[loc "root";length_chunk;loc "out"].
Theorem mix_length_frame {F}(s t:state 64 F) scratch out ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
has_word s(strlit "out")out ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_mix_in_length,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C Sc O Fit Room E;change(evaluate(Seq clear_length(Seq store_length(Seq hash_length(panLang.Return(panLang.Const(n2w 0))))),s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence clear_length _ _ _ _ eq_refl E) as(u & Clear & Tail).
destruct(returning_sequence store_length _ _ _ _ eq_refl Tail) as(v & Store & Last).
destruct(returning_sequence hash_length _ _ _ _ eq_refl Last) as(z & Hash & Ret).
destruct(dynamic_clear_range s u length_chunk (panLang.Const(n2w 32)) scratch 32 C Sc eq_refl ltac:(vm_compute;reflexivity) Fit Clear) as(Lu & Gu & Wu).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C) as Cu.
assert(Fn:FLOOKUP guest_table(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_le64,One))) by(vm_compute;reflexivity).
assert(Su:eval u length_chunk=Some(ValWord scratch)) by(change(FLOOKUP(globals u)(strlit "ssz_len_chunk")=Some(ValWord scratch));rewrite Gu;exact Sc).
destruct(scalar_writer_range _ _ _ _ _ Fn ltac:(discriminate) st_le64_range F u v length_chunk (loc "len") scratch Cu Su ltac:(lia) Store) as(Lv & Wv).
assert(Ov:has_word v(strlit "out")out) by(unfold has_word;rewrite Lv,Lu;exact O).
pose proof(sha_pair_call_frame v z (loc "root") length_chunk (loc "out") out (eq_trans(evaluate_code_invariant _ _ _ _ Store)Cu) Ov Room Hash) as Wz.
rewrite(return_zero_state _ _ _ Ret);intros a S D;change(memory z a=memory s a);rewrite(Wz a D),(Wv a) by lia;exact(Wu a S).
Qed.
End Qz666.

Module Qz667.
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
Import Qzb Qz75 Qz1f Qzd Qzf Qz8e Qz29c Qzf3 Qz8a Qz22 Qz1d5.
Open Scope N_scope.
Import Qz2f2 Qzc Qz29d.
Section MergeCursors.
Variables (i j:mlstring).
Definition cursor_slots {F} (s:state 64 F) a b:=has_word s i a /\ has_word s j b.
Definition advances_one {F} p:=forall (s t:state 64 F) a b,cursor_slots s a b ->evaluate(p,s)=(None,t) ->
cursor_slots t (a+n2w 1)%w b \/ cursor_slots t a (b+n2w 1)%w.
Lemma fixed_strides {F} p x y (s t:state 64 F) a b:
framed_stride i p=Some x ->framed_stride j p=Some y ->cursor_slots s a b ->evaluate(p,s)=(None,t) ->
cursor_slots t (a+n2w x)%w (b+n2w y)%w.
Proof.
intros X Y (A & B) E;pose proof(framed_stride_sound i p x X s a A) as I;
pose proof(framed_stride_sound j p y Y s b B) as J;rewrite E in I,J;split;assumption.
Qed.
Lemma advance_fixed {F} p:(framed_stride i p=Some 1 /\ framed_stride j p=Some 0) \/
(framed_stride i p=Some 0 /\ framed_stride j p=Some 1) ->@advances_one F p.
Proof.
intros [(X & Y)|(X & Y)] s t a b Slots E;
pose proof(fixed_strides p _ _ s t a b X Y Slots E) as D;rewrite(proj1 WORD_ADD_0) in D;auto.
Qed.
Lemma advance_choice {F} g p q:@advances_one F p ->@advances_one F q ->@advances_one F (If g p q).
Proof.
intros P Q s t a b Slots E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g) as [[[w]| | ]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma advance_framed_tail {F} p q:@advances_one F p ->framed_stride i q=Some 0 ->framed_stride j q=Some 0 ->
@advances_one F (Seq p q).
Proof.
intros P X Y s t a b Slots E;destruct(seq_done _ _ _ _ E) as (u & Head & Tail).
destruct(P _ _ _ _ Slots Head) as [Step|Step];
pose proof(fixed_strides q 0 0 u t _ _ X Y Step Tail) as D;rewrite !(proj1 WORD_ADD_0) in D;auto.
Qed.
Lemma slots_enter {F} (s t:state 64 F) k v a b:k<>i ->k<>j ->cursor_slots s a b ->
cursor_slots(set_var k v(set_locals(locals s)t)) a b.
Proof.
intros I J (A & B);unfold cursor_slots,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat destruct(decide _);intuition congruence.
Qed.
Lemma slots_leave {F} (s t:state 64 F) k a b:k<>i ->k<>j ->cursor_slots t a b ->cursor_slots(leave_local s t k) a b.
Proof. intros I J (A & B);split;apply leave_word;assumption. Qed.
Lemma advance_decl {F} k sh e p:k<>i ->k<>j ->@advances_one F p ->@advances_one F(Dec k sh e p).
Proof.
intros I J P s t a b Slots E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & V & Tail & ->).
assert(Inside:cursor_slots (set_var k v s) a b) by exact(slots_enter s s k v a b I J Slots).
destruct(P _ _ _ _ Inside Tail);[left|right];apply slots_leave;assumption.
Qed.
Lemma advance_binding {F} k sh fn args p:k<>i ->k<>j ->@advances_one F p ->@advances_one F(DecCall k sh fn args p).
Proof.
intros I J P s t a b Slots E;destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & u & _ & _ & _ & Tail & ->).
destruct(P _ _ _ _ (slots_enter s z k val a b I J Slots) Tail);[left|right];apply slots_leave;assumption.
Qed.
End MergeCursors.
Theorem merge_advances {F}:@advances_one (strlit "i")(strlit "j") F (snd merge_parts).
Proof.
do 2 (apply advance_decl;[discriminate|discriminate|]).
apply advance_binding;[discriminate|discriminate|].
apply advance_framed_tail;[|reflexivity|reflexivity].
apply advance_choice;apply advance_fixed;[left|right];split;reflexivity.
Qed.
End Qz667.

Module Qz668.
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
Import Qzb Qz75 Qz1f Qzd Qzf Qz8e Qz29c Qzf3 Qz8a Qz22 Qz1d5.
Open Scope N_scope.
Import Qz2f2 Qz1d0 Qzf6 Qz1e Qzeb Qz6f Qzc Qz29d Qz2f1 Qz102 Qz2b7 Qzfc Qz1e3.




Definition row_cost parts price cap:=statement_steps(sort_loop parts)+(statement_steps(sort_loop parts)+price)*cap.












Definition sort_leaf:=normal_quote bal_fixed.
















Lemma reached_bal_fixed {F} root (start:state 64 F):reached_env root start bal_fixed.
Proof. intros f ps p sh n D P;apply everywhere_reached;exact(bal_fixed_sound _ _ _ _ _ D P). Qed.
End Qz668.

Module Qz669.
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
Import Qzb Qz75 Qz1f Qzd Qzf Qz8e Qz29c Qzf3 Qz8a Qz22 Qz1d5.
Open Scope N_scope.
Import Qzc Qz29d.
Import Qz667 Qz102 Qz668 Qzf6 Qz1d0 Qz1e Qz6f Qzeb Qz286 Qz70.
Import Qz2f2.
Lemma small_signed_lt {F} (s:state 64 F) k1 k2 (x y v:word 64):
has_word s k1 x ->has_word s k2 y ->w2n x<INT_MIN 64 ->w2n y<INT_MIN 64 ->
eval s(Cmp Less (Var Local k1)(Var Local k2))=Some(ValWord v) ->v<>n2w 0 ->w2n x<w2n y.
Proof.
intros X Y S T E Nz;cbn [eval] in E;rewrite X,Y in E;cbn [ValWord word_cmp] in E.
rewrite word_lt_Zs in E;unfold Zs in E;destruct(N.leb_spec (INT_MIN 64)(w2n x));[lia|];
destruct(N.leb_spec (INT_MIN 64)(w2n y));[lia|];destruct(Z.ltb_spec (Z.of_N(w2n x))(Z.of_N(w2n y)));[lia|].
injection E as <-;contradiction.
Qed.
End Qz669.

Module Qz66a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Import Qz662 Qz663.
Import Qz664 Qz669 Qz2f2 Qz3ab.
Lemma normal_guarded_while {F}(P:state 64 F->Prop) g body:
ordinary_with_bytes body=true ->
(forall s t w,P s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->evaluate(body,dec_clock s)=(None,t) ->P t) ->
forall s t,P s ->evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Safe Step s;remember(clock s) as fuel;revert s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> t Inv E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s g) as[[[w]| | ]|] eqn:G;try discriminate E.
destruct(negb _) eqn:On in E;[|injection E as <-;exact Inv].
assert(Nz:w<>n2w 0) by(intro Eq;subst;discriminate On).
destruct(clock s=?0) eqn:T;[discriminate E|apply N.eqb_neq in T].
destruct(evaluate(body,dec_clock s)) as[[r|]u] eqn:B in E.
- pose proof(byte_flow_sound body Safe _ _ _ B) as Bad;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B) as Time;change(clock u<=clock s-1) in Time.
exact(IH(clock u) ltac:(lia) u eq_refl t (Step s u w Inv G Nz B) E).
Qed.
Definition merkle_stride k:=indexed_address(strlit "buf")(strlit "j")k.
Definition merkle_right:=Op Add[loc "buf";Panop Mul[loc "j";panLang.Const(n2w 64)];panLang.Const(n2w 32)].
Definition compress_pair:=discard "sha256_pair"[merkle_stride 64;merkle_right;merkle_stride 32].
Definition advance_pair:prog 64:=Assign Local(strlit "j")(increment(strlit "j")(n2w 1)).
Definition layer_loop:=While(Cmp Less(loc "j")(loc "half"))(Seq compress_pair advance_pair).
Theorem merkle_pair_layer {F}(s t:state 64 F) buf half size:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "j")(n2w 0) ->has_word s(strlit "half")(n2w half) ->
half<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->
evaluate(layer_loop,s)=(None,t) ->unchanged_around_bytes s t(w2n buf)(size*32).
Proof.
intros C Buf J Half Small Cap Room E a Sep.
set(P:=fun u:state 64 F=>code u=guest_table /\has_word u(strlit "buf")buf /\has_word u(strlit "half")(n2w half) /\
memory u a=memory s a /\exists i,i<=half /\has_word u(strlit "j")(n2w i)).
assert(Init:P s) by(unfold P;split;[exact C|];split;[exact Buf|];split;[exact Half|];split;[reflexivity|exists 0;split;[lia|exact J]]).
assert(R:P t).
{ refine(normal_guarded_while P (Cmp Less(loc "j")(loc "half")) (Seq compress_pair advance_pair) eq_refl _ s t Init E).
intros st u w (Code & B & H & Cell & i & I & Ji) G Nz Step.
assert(Bi:w2n(n2w i:word 64)=i) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in Cap;lia]).
assert(Bh:w2n(n2w half:word 64)=half) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in Cap;lia]).
pose proof(small_signed_lt st _ _ _ _ _ Ji H ltac:(rewrite Bi;change(INT_MIN 64) with 9223372036854775808;change(2^58) with 288230376151711744 in Cap;lia) ltac:(rewrite Bh;change(INT_MIN 64) with 9223372036854775808;change(2^58) with 288230376151711744 in Cap;lia) G Nz) as Less;rewrite Bi,Bh in Less.
destruct(seq_done _ _ _ _ Step) as(z & Hash & Inc).
assert(D:eval(dec_clock st)(merkle_stride 32)=Some(ValWord(buf+n2w(i*32))%w)).
{ unfold merkle_stride;rewrite(indexed_eval (dec_clock st) _ _ _ _ 32 B Ji);unfold indexed_word;rewrite word_mul_n2w;reflexivity. }
assert(Offset:w2n(buf+n2w(i*32))%w=w2n buf+i*32) by(apply frame_slot_offset;lia).
pose proof(sha_pair_call_frame (dec_clock st) z _ _ _ _ Code D ltac:(rewrite Offset;lia) Hash) as W.
destruct(ordinary_call_exit _ _ _ _ _ Hash Logic.I) as(vs & pc & ls & sh & ret & mid & Args & Look & Run & _ & Eq).
assert(L:locals z=locals st) by(rewrite Eq;reflexivity).
assert(Jz:has_word z(strlit "j")(n2w i)) by(unfold has_word;rewrite L;exact Ji).
rewrite evaluate_eqn in Inc;cbn [advance_pair evaluate_body] in Inc;rewrite(increment_eval z _ _ (n2w 1) Jz),word_add_n2w in Inc.
destruct(is_valid_value _ _ _ _) in Inc;[injection Inc as <-|discriminate Inc].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code)|];split;[unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact B|].
split;[unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact H|].
split;[exact(eq_trans(W a ltac:(rewrite Offset;lia))Cell)|exists(i+1);split;[lia|unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]. }
exact(proj1(proj2(proj2(proj2 R)))).
Qed.
End Qz66a.

Module Qz66b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Import Qz662 Qz663.
Import Qz664 Qz669 Qz2f2 Qz3ab.
Import Qz66a.
Definition half_count:exp 64:=panLang.Shift ast.Lsr(loc "cur")(panLang.Const(n2w 1)).
Definition halve_layer:prog 64:=Assign Local(strlit "cur")(loc "half").
Definition combine_layer:=Dec(strlit "half")One half_count
(Dec(strlit "j")One(panLang.Const(n2w 0))(Seq layer_loop halve_layer)).
Definition combine_layers:=While(Cmp Less(panLang.Const(n2w 1))(loc "cur"))combine_layer.
Lemma layer_half_eval {F}(s:state 64 F) n:has_word s(strlit "cur")(n2w n) ->n<dimword 64 ->
eval s half_count=Some(ValWord(n2w(n/2))).
Proof.
intros Nw Small;cbn [half_count eval loc];rewrite Nw.
change(Some(ValWord(word_lsr(n2w n:word 64)1))=Some(ValWord(n2w(n/2)))).
rewrite word_lsr_n2w_div,w2n_n2w,N.mod_small by exact Small;reflexivity.
Qed.
Lemma combine_one_layer {F}(s t:state 64 F) buf n size:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "cur")(n2w n) ->
n<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(combine_layer,s)=(None,t) ->
has_word t(strlit "cur")(n2w(n/2)) /\unchanged_around_bytes s t(w2n buf)(size*32).
Proof.
intros C Buf Nw Small Cap Room E;destruct(normal_decl _ _ _ _ _ _ E) as(val & fin & V & Body & ->).
rewrite(layer_half_eval s n Nw ltac:(change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in Cap;lia)) in V;injection V as <-.
destruct(normal_decl _ _ _ _ _ _ Body) as(val & z & [= <-] & SeqRun & ->).
destruct(seq_done _ _ _ _ SeqRun) as(mid & Inner & Inc).
lazymatch type of Inner with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Half:has_word b(strlit "half")(n2w(n/2))) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(B:has_word b(strlit "buf")buf) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf).
assert(J:has_word b(strlit "j")(n2w 0)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(merkle_pair_layer b mid buf (n/2) size C B J Half ltac:(lia) Cap Room Inner) as Mem.
assert(Hm:has_word mid(strlit "half")(n2w(n/2))) by(unfold has_word;rewrite(framed_sound (strlit "half") layer_loop eq_refl _ _ _ Inner Logic.I);exact Half).
rewrite evaluate_eqn in Inc;cbn [halve_layer evaluate_body eval loc] in Inc;rewrite Hm in Inc;destruct(is_valid_value _ _ _ _) in Inc;[injection Inc as <-|discriminate Inc].
split;[apply leave_word;[discriminate|];apply leave_word;[discriminate|];apply bind_same|exact Mem].
Qed.
Theorem combine_layers_range {F}(s t:state 64 F) buf n size:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "cur")(n2w n) ->
n<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(combine_layers,s)=(None,t) ->
unchanged_around_bytes s t(w2n buf)(size*32).
Proof.
intros C Buf Nw Small Cap Room E a Sep.
set(P:=fun x:state 64 F=>code x=guest_table /\has_word x(strlit "buf")buf /\ memory x a=memory s a /\
exists i,i<=size /\has_word x(strlit "cur")(n2w i)).
assert(Init:P s) by(unfold P;repeat split;try assumption;exists n;auto).
assert(End:P t).
{ refine(normal_guarded_while P _ combine_layer eq_refl _ s t Init E).
intros x z w (Code & B & Mem & i & I & Curr) _ _ Run.
destruct(combine_one_layer (dec_clock x) z buf i size Code B Curr I Cap Room Run) as(K & W).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)|].
split;[unfold has_word;rewrite(framed_sound (strlit "buf") combine_layer eq_refl _ _ _ Run Logic.I);exact B|].
split;[exact(eq_trans(W a Sep)Mem)|exists(i/2);split;[lia|exact K]]. }
exact(proj1(proj2(proj2 End))).
Qed.
End Qz66b.

Module Qz66c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Import Qz662 Qz663.
Import Qz664 Qz669 Qz2f2 Qz3ab.
Import Qz66a.
Definition next_zero_hash:exp 64:=Op Add[Var Global(strlit "zero_hashes");Panop Mul[loc "d";panLang.Const(n2w 32)]].
Definition extend_root:=discard "sha256_pair"[loc "buf";next_zero_hash;loc "buf"].
Definition advance_depth:prog 64:=Assign Local(strlit "d")(increment(strlit "d")(n2w 1)).
Definition extend_loop:=While(Cmp Less(loc "d")(loc "target"))(Seq extend_root advance_depth).
Lemma merkle_extend_range {F}(s t:state 64 F) buf:code s=guest_table ->has_word s(strlit "buf")buf ->
w2n buf+32<=dimword 64 ->evaluate(extend_loop,s)=(None,t) ->unchanged_around_bytes s t(w2n buf)32.
Proof.
intros C Buf Fit E a Sep;set(P:=fun x:state 64 F=>code x=guest_table /\has_word x(strlit "buf")buf /\memory x a=memory s a).
assert(R:P t).
{ refine(normal_guarded_while P _ (Seq extend_root advance_depth) eq_refl _ s t (conj C(conj Buf eq_refl)) E).
intros x u w (Code & B & M) _ _ Run;destruct(seq_done _ _ _ _ Run) as(z & Hash & D).
pose proof(sha_pair_call_frame (dec_clock x) z (loc "buf") next_zero_hash (loc "buf") buf Code B Fit Hash) as W.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)|].
split;[unfold has_word;rewrite(framed_sound (strlit "buf") (Seq extend_root advance_depth) eq_refl _ _ _ Run Logic.I);exact B|].
rewrite evaluate_eqn in D;cbn [advance_depth evaluate_body] in D;destruct(eval z _);[destruct(is_valid_value _ _ _ _)|];try discriminate D;injection D as <-.
exact(eq_trans(W a Sep)M). }
exact(proj2(proj2 R)).
Qed.
Definition deliver_root:=discard "memcpy"[loc "out";loc "buf";panLang.Const(n2w 32)].
Definition release_merkle:=discard "heap_release"[loc "mark"].
Definition extension_tail:=Seq extend_loop(Seq deliver_root(Seq release_merkle(panLang.Return(panLang.Const(n2w 0))))).
Theorem merkle_extension_tail {F}(s t:state 64 F) buf out ret:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "out")out ->
w2n buf+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(extension_tail,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n buf \/ w2n buf+32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B O Fit Room E;destruct(seq_return_after extend_loop _ _ _ _ (fun x z v X=>byte_flow_sound extend_loop eq_refl x z _ X) E) as(u & Loop & Body).
destruct(returning_sequence deliver_root _ _ _ _ eq_refl Body) as(v & Copy & Rest).
destruct(returning_sequence release_merkle _ _ _ _ eq_refl Rest) as(z & Rel & R).
pose proof(merkle_extend_range s u buf C B Fit Loop) as W.
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite(framed_sound(strlit "out")extend_loop eq_refl _ _ _ Loop Logic.I);exact O).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) as Cu.
pose proof(Qz422.copy_call_range u v (loc "out")(loc "buf")(panLang.Const(n2w 32)) out 32 Cu Ou eq_refl ltac:(vm_compute;reflexivity) Room Copy) as V.
destruct(ordinary_call_exit _ _ _ _ _ Rel Logic.I) as(vs & pc & ls & sh & rv & mid & Args & L & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One))) by(vm_compute;reflexivity).
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu) in L;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ Fn L) as ->.
destruct(returning_sequence (Assign Global(strlit "heap_ptr")(loc "m")) _ _ _ _ eq_refl Run) as(last & StorePtr & End).
rewrite(return_zero_state _ _ _ End) in R;rewrite(return_zero_state _ _ _ R).
rewrite evaluate_eqn in StorePtr;cbn [evaluate_body] in StorePtr;destruct(eval _ _) in StorePtr;[destruct(is_valid_value _ _ _ _) in StorePtr|];try discriminate StorePtr;injection StorePtr as <-.
intros a S D;change(memory v a=memory s a);rewrite(V a D);exact(W a S).
Qed.
End Qz66c.

Module Qz66d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Import Qz662 Qz663.
Import Qz3ab.
Definition pack_count_expr:exp 64:=panLang.Shift ast.Lsr(increment(strlit "n")(n2w 31))(panLang.Const(n2w 5)).
Definition pack_size_expr:exp 64:=Panop Mul[loc "count";panLang.Const(n2w 32)].
Definition pack_copy:=discard "memcpy"[loc "buf";loc "p";loc "n"].
Definition pack_padding:=dynamic_clear(Op Add[loc "buf";loc "n"])(Op Sub[pack_size_expr;loc "n"]).
Definition pack_result:prog 64:=panLang.Return(panLang.RStruct[loc "buf";loc "count"]).
Lemma pack_count_eval {F}(s:state 64 F) n:has_word s(strlit "n")(n2w n) ->n+31<dimword 64 ->
eval s pack_count_expr=Some(ValWord(n2w((n+31)/32))).
Proof.
intros Nw Fit;cbn [pack_count_expr eval increment extra.OPT_MMAP];rewrite Nw.
change(Some(ValWord(word_lsr((n2w n:word 64)+n2w 31)%w 5))=Some(ValWord(n2w((n+31)/32)))).
rewrite word_add_n2w,word_lsr_n2w_div,w2n_n2w,N.mod_small by lia;reflexivity.
Qed.
Lemma pack_size_eval {F}(s:state 64 F) count:has_word s(strlit "count")(n2w count) ->
eval s pack_size_expr=Some(ValWord(n2w(count*32))).
Proof. intro Count;cbn [pack_size_expr eval loc extra.OPT_MMAP];rewrite Count;change(Some(ValWord((n2w count:word 64)*n2w 32)%w)=Some(ValWord(n2w(count*32))));rewrite word_mul_n2w;reflexivity. Qed.
Definition pack_tail:=Seq pack_copy(Seq pack_padding pack_result).
Lemma pack_tail_frame {F}(s t:state 64 F) buf n count ret:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "count")(n2w count) ->
n<=count*32 ->count*32+32<dimword 64 ->w2n buf+count*32<dimword 64 ->
evaluate(pack_tail,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord buf;ValWord(n2w count)] /\unchanged_around_bytes s t(w2n buf)(count*32).
Proof.
intros C Buf Nw Count Low Fit Room E;destruct(returning_sequence pack_copy _ _ _ _ eq_refl E) as(u & Copy & Rest).
destruct(returning_sequence pack_padding _ _ _ _ eq_refl Rest) as(z & Pad & R).
pose proof(Qz422.copy_call_range s u (loc "buf")(loc "p")(loc "n")buf n C Buf Nw ltac:(lia) ltac:(lia) Copy) as W.
destruct(ordinary_call_exit _ _ _ _ _ Copy Logic.I) as(vs & pc & ls & sh & rv & mid & Args & Look & Run & _ & Eq).
assert(L:locals u=locals s) by(rewrite Eq;reflexivity).
assert(Bu:has_word u(strlit "buf")buf) by(unfold has_word;rewrite L;exact Buf).
assert(Nu:has_word u(strlit "n")(n2w n)) by(unfold has_word;rewrite L;exact Nw).
assert(Ku:has_word u(strlit "count")(n2w count)) by(unfold has_word;rewrite L;exact Count).
assert(Addr:eval u(Op Add[loc "buf";loc "n"])=Some(ValWord(buf+n2w n)%w)) by(exact(add_locals_eval u "buf" "n" buf (n2w n) Bu Nu)).
assert(Size:eval u(Op Sub[pack_size_expr;loc "n"])=Some(ValWord(n2w(count*32-n)))).
{ cbn [eval extra.OPT_MMAP loc];rewrite(pack_size_eval u count Ku),Nu;rewrite n2w_sub by exact Low;reflexivity. }
assert(End:w2n(buf+n2w n)%w=w2n buf+n) by(apply frame_slot_offset;lia).
destruct(dynamic_clear_range u z _ _ (buf+n2w n)%w (count*32-n) (eq_trans(evaluate_code_invariant _ _ _ _ Copy)C) Addr Size
ltac:(lia) ltac:(rewrite End;lia) Pad) as(Lz & _ & P).
assert(Bz:has_word z(strlit "buf")buf) by(unfold has_word;rewrite Lz;exact Bu).
assert(Kz:has_word z(strlit "count")(n2w count)) by(unfold has_word;rewrite Lz;exact Ku).
rewrite evaluate_eqn in R;cbn [pack_result evaluate_body eval loc extra.OPT_MMAP] in R;rewrite Bz,Kz in R.
injection R as <- <-.
split;[reflexivity|];intros a Sep;change(memory z a=memory s a);rewrite(P a) by(rewrite End;lia);apply W;lia.
Qed.
Theorem pack_bytes_output {F}(s t:state 64 F) hp n ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "n")(n2w n) ->
n+63<dimword 64 ->evaluate(function_body guestFn_pack_bytes,s)=(Some(panSem.Return ret),t) ->
let count:=(n+31)/32 in ret=panSem.RStruct[ValWord hp;ValWord(n2w count)] /\
w2n hp+count*32<=w2n(heap_next hp(n2w(count*32))) /\w2n(heap_next hp(n2w(count*32)))<=w2n heap_limit /\
unchanged_around_bytes s t(w2n hp)(count*32).
Proof.
intros C H Fit Nw Small E;set(count:=(n+31)/32);cbv zeta;fold count.
change(evaluate(Dec(strlit "count")One pack_count_expr(DecCall(strlit "buf")One(strlit "alloc")[pack_size_expr]pack_tail),s)=(Some(panSem.Return ret),t)) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & V & Body & ->).
rewrite(pack_count_eval s n Nw ltac:(lia)) in V;injection V as <-;fold count in Body|-*.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Count:has_word b(strlit "count")(n2w count)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(vs & pc & ls & sh & val & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;rewrite(pack_size_eval b count Count) in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(C:code b=guest_table),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w(count*32)) val C eq_refl Call) as(p & Hp & Room & Ceiling & -> & Mem & _) end.
change(heap_ptr_at s p) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-.
assert(Round:n<=count*32<=n+31) by(unfold count;lia).
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x) in * end.
assert(Bu:has_word u(strlit "buf")hp) by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nu:has_word u(strlit "n")(n2w n)) by(unfold u,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nw).
assert(Ku:has_word u(strlit "count")(n2w count)) by(unfold u,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt(heap_next hp(n2w(count*32)))) as Limit.
destruct(pack_tail_frame u last hp n count ret (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Bu Nu Ku ltac:(lia) ltac:(lia) ltac:(lia) Tail) as(R & W).
split;[exact R|];split;[exact Room|];split;[exact Ceiling|];intros a Sep;change(memory last a=memory s a);rewrite(W a Sep);exact(f_equal(fun m=>m a)Mem).
Qed.
End Qz66d.

Module Qz66e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Import Qz662 Qz663.
Import Qz664 Qz669 Qz2f2 Qz3ab.
Import Qz66a.
Import Qz66b Qz66c Qz66d.
Definition finish_layers:=Dec(strlit "d")One(loc "dn")extension_tail.
Definition fold_layers:=Dec(strlit "cur")One(loc "size")(Seq combine_layers finish_layers).
Lemma merkle_fold_frame {F}(s t:state 64 F) buf out size ret:code s=guest_table ->
has_word s(strlit "buf")buf ->has_word s(strlit "size")(n2w size) ->has_word s(strlit "out")out ->
1<=size<=2^58 ->w2n buf+size*32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(fold_layers,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n buf \/w2n buf+size*32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B Sz O Cap Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E) as(val & fin & Val & Both & ->).
change(FLOOKUP(locals s)(strlit "size")=Some val) in Val;unfold has_word in Sz;rewrite Sz in Val;injection Val as <-.
destruct(seq_return_after combine_layers _ _ _ _ (fun x z v X=>byte_flow_sound combine_layers eq_refl x z _ X) Both) as(u & Loop & Finish).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Bb:has_word b(strlit "buf")buf) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B).
assert(Ob:has_word b(strlit "out")out) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(Cur:has_word b(strlit "cur")(n2w size)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(combine_layers_range b u buf size size C Bb Cur ltac:(lia) ltac:(lia) Fit Loop) as W.
destruct(returned_decl _ _ _ _ _ _ _ Finish) as(depth & z & _ & Tail & ->).
lazymatch type of Tail with evaluate(_,?x)=_=>set(e:=x) in * end.
assert(Be:has_word e(strlit "buf")buf) by(unfold e,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(framed_sound(strlit "buf")combine_layers eq_refl _ _ _ Loop Logic.I);exact Bb).
assert(Oe:has_word e(strlit "out")out) by(unfold e,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,(framed_sound(strlit "out")combine_layers eq_refl _ _ _ Loop Logic.I);exact Ob).
pose proof(merkle_extension_tail e z buf out ret (eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) Be Oe ltac:(lia) Room Tail) as Done.
intros a S D;change(memory z a=memory s a);exact(eq_trans(Done a ltac:(lia) D)(W a S)).
Qed.
Definition scaled_chunk (x:exp 64):=Panop Mul[x;panLang.Const(n2w 32)].
Lemma scaled_chunk_eval {F}(s:state 64 F) x n:eval s x=Some(ValWord(n2w n)) ->
eval s(scaled_chunk x)=Some(ValWord(n2w(n*32))).
Proof. intro X;cbn [scaled_chunk eval extra.OPT_MMAP];rewrite X;change(Some(ValWord((n2w n:word 64)*n2w 32)%w)=Some(ValWord(n2w(n*32))));rewrite word_mul_n2w;reflexivity. Qed.
Definition load_chunks:=discard "memcpy"[loc "buf";loc "p";scaled_chunk(loc "n")].
Definition zero_tail:=dynamic_clear(Op Add[loc "buf";scaled_chunk(loc "n")])(scaled_chunk(Op Sub[loc "size";loc "n"])).
Definition fill_then_fold:=Seq load_chunks(Seq zero_tail fold_layers).
Lemma filled_merkle_buffer {F}(s t:state 64 F) buf out n size ret:code s=guest_table ->
has_word s(strlit "buf")buf ->has_word s(strlit "size")(n2w size) ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "out")out ->1<=size<=2^58 ->n<=size ->w2n buf+size*32<dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(fill_then_fold,s)=(Some(panSem.Return ret),t) ->
forall a,(w2n a+8<=w2n buf \/w2n buf+size*32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B Sz Nw O Cap Small Fit Room E;destruct(returning_sequence load_chunks _ _ _ _ eq_refl E) as(u & Copy & Rest).
destruct(returning_sequence zero_tail _ _ _ _ eq_refl Rest) as(z & Clear & Tail).
assert(Width:size*32+32<dimword 64) by(change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in Cap;lia).
pose proof(Qz422.copy_call_range s u (loc "buf")(loc "p")(scaled_chunk(loc "n")) buf (n*32) C B (scaled_chunk_eval s (loc "n") n Nw) ltac:(lia) ltac:(lia) Copy) as W.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C) as Cu.
destruct(ordinary_call_exit _ _ _ _ _ Copy Logic.I) as(vs & pc & ls & sh & rv & mid & Args & L & Run & _ & Eq).
assert(Lu:locals u=locals s) by(rewrite Eq;reflexivity).
assert(Bu:has_word u(strlit "buf")buf) by(unfold has_word;rewrite Lu;exact B).
assert(Nu:has_word u(strlit "n")(n2w n)) by(unfold has_word;rewrite Lu;exact Nw).
assert(Su:has_word u(strlit "size")(n2w size)) by(unfold has_word;rewrite Lu;exact Sz).
assert(A:eval u(Op Add[loc "buf";scaled_chunk(loc "n")])=Some(ValWord(buf+n2w(n*32))%w)).
{ change(eval u(indexed_address(strlit "buf")(strlit "n")32)=Some(ValWord(buf+n2w(n*32))%w));rewrite(indexed_eval u _ _ _ _ 32 Bu Nu);unfold indexed_word;rewrite word_mul_n2w;reflexivity. }
assert(Z:eval u(scaled_chunk(Op Sub[loc "size";loc "n"]))=Some(ValWord(n2w((size-n)*32)))).
{ apply scaled_chunk_eval;cbn [eval loc extra.OPT_MMAP];rewrite Su,Nu,n2w_sub by lia;reflexivity. }
assert(Off:w2n(buf+n2w(n*32))%w=w2n buf+n*32) by(apply frame_slot_offset;lia).
destruct(dynamic_clear_range u z _ _ (buf+n2w(n*32))%w ((size-n)*32) Cu A Z ltac:(lia) ltac:(rewrite Off;lia) Clear) as(Lz & _ & V).
assert(Bz:has_word z(strlit "buf")buf) by(unfold has_word;rewrite Lz,Lu;exact B).
assert(Oz:has_word z(strlit "out")out) by(unfold has_word;rewrite Lz,Lu;exact O).
assert(SzZ:has_word z(strlit "size")(n2w size)) by(unfold has_word;rewrite Lz,Lu;exact Sz).
pose proof(merkle_fold_frame z t buf out size ret (eq_trans(evaluate_code_invariant _ _ _ _ Clear)Cu) Bz SzZ Oz Cap ltac:(lia) Room Tail) as Done.
intros a S D;rewrite(Done a S D),(V a) by(rewrite Off;lia);apply W;lia.
Qed.
End Qz66e.

Module Qz66f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Definition tree_power:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1))(loc "d").
Definition tree_guard:=Cmp Lower tree_power(loc "n").
Definition tree_step:prog 64:=Assign Local(strlit "d")(increment(strlit "d")(n2w 1)).
Definition tree_loop:=While tree_guard tree_step.
Lemma tree_power_value {F}(s:state 64 F) i:has_word s(strlit "d")(n2w i) ->i<64 ->
eval s tree_power=Some(ValWord(n2w(2^i))).
Proof.
intros D Fit;cbn [tree_power loc eval];rewrite D.
change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl(n2w 1:word 64)(w2n(n2w i:word 64)))=Some(ValWord(n2w(2^i)))).
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
unfold wordLang.word_sh;assert(B:(dimindex 64<=?i)=false) by(apply N.leb_gt;exact Fit).
rewrite B,Bool.andb_false_r;unfold word_lsl;assert(S:(dimindex 64-1 <? i)=false) by(apply N.ltb_ge;change( i<=63);lia);rewrite S;change(Some(ValWord(n2w(1*2^i):word 64))=Some(ValWord(n2w(2^i))));rewrite N.mul_1_l;reflexivity.
Qed.
Lemma tree_guard_value {F}(s:state 64 F) n i:n<=2^58 ->i<=58 ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "d")(n2w i) ->
eval s tree_guard=Some(ValWord(if 2^i <? n then n2w 1 else n2w 0)).
Proof.
intros Bound I Nw D;cbn [tree_guard eval loc];rewrite(tree_power_value s i D ltac:(lia)),Nw.
cbn [ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w.
assert(P:2^i<=2^58) by(apply N.pow_le_mono_r;lia).
rewrite !N.mod_small by(change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in *;lia);reflexivity.
Qed.
Lemma tree_width_loop {F}(s t:state 64 F) n i:n<=2^58 ->i<=58 ->(i=0 \/ 2^(i-1)<n) ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "d")(n2w i) ->evaluate(tree_loop,s)=(None,t) ->
exists d,has_word t(strlit "d")(n2w d) /\d<=58 /\n<=2^d /\(d=0 \/2^(d-1)<n).
Proof.
intros Bound;remember(clock s) as fuel;revert s t i Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s t i -> I Min Nw D E;rewrite evaluate_eqn in E;cbn [tree_loop evaluate_body] in E;rewrite(tree_guard_value s n i Bound I Nw D) in E.
destruct(N.ltb_spec (2^i)n) as[Less|Done].
2:{ change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E;injection E as <-;exists i;auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E;destruct(clock s=?0) eqn:T;[discriminate E|apply N.eqb_neq in T];rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn tree_step) in E;cbn [tree_step evaluate_body] in E;rewrite(increment_eval (dec_clock s) _ _ (n2w 1) D),word_add_n2w in E.
destruct(is_valid_value _ _ _ _) in E;[|discriminate E].
change(evaluate(tree_loop,set_kvar Local(strlit "d")(ValWord(n2w(i+1)))(dec_clock s))=(None,t)) in E.
lazymatch type of E with evaluate(_,?x)=_=>set(u:=x) in * end.
apply(IH(clock u) ltac:(change(clock s-1<clock s);lia) u t (i+1) eq_refl);[destruct(N.eq_dec i 58);subst;lia|right;replace(i+1-1) with i by lia;exact Less| | |exact E].
- unfold u,has_word;cbn [set_kvar set_var set_locals set_clock dec_clock locals];rewrite FLOOKUP_UPDATE;exact Nw.
- unfold u,has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem merkle_log_width {F}(s t:state 64 F) n ret:n<=2^58 ->has_word s(strlit "n")(n2w n) ->
evaluate(function_body guestFn_ceil_log2,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord(n2w d) /\d<=58 /\n<=2^d /\(d=0 \/2^(d-1)<n).
Proof.
intros Fit Nw E;destruct(returned_decl _ _ _ _ _ _ _ E) as(val & fin & [= <-] & Body & ->).
destruct(seq_return_after tree_loop _ _ _ _ (fun a b v X=>byte_flow_sound tree_loop eq_refl a b _ X) Body) as(u & Loop & R).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Nb:has_word b(strlit "n")(n2w n)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Db:has_word b(strlit "d")(n2w 0)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(tree_width_loop b u n 0 Fit ltac:(lia) (or_introl eq_refl) Nb Db Loop) as(d & Du & Top & Size & Min).
rewrite evaluate_eqn in R;cbn [evaluate_body eval] in R;rewrite Du in R;destruct(_<=?_) in R;[injection R as <- _|discriminate R].
exists d;auto.
Qed.
End Qz66f.

Module Qz670.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Import Qz662 Qz663.
Import Qz664 Qz669 Qz2f2 Qz3ab.
Import Qz66a.
Import Qz66e Qz66f Qz66d.
Definition width_power:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1))(loc "dn").
Definition allocate_chunks:=DecCall(strlit "buf")One(strlit "alloc")[scaled_chunk(loc "size")]fill_then_fold.
Definition reserve_layers:=Dec(strlit "size")One width_power allocate_chunks.
Definition new_merkle_frame {F}(s t:state 64 F)(hp out:word 64):=forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Lemma reserve_merkle_frame {F}(s t:state 64 F) hp out n d ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->
w2n out+32<=dimword 64 ->evaluate(reserve_layers,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw D Nfit Top Room E;destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Size & Body & ->).
assert(Pow:eval s width_power=Some(ValWord(n2w(2^d)))).
{ cbn [width_power eval loc];rewrite D.
change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl(n2w 1:word 64)(w2n(n2w d:word 64)))=Some(ValWord(n2w(2^d)))).
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
unfold wordLang.word_sh;assert(B:(dimindex 64<=?d)=false) by(apply N.leb_gt;change(d<64);lia).
rewrite B,Bool.andb_false_r,WORD_MUL_LSL,word_mul_n2w,N.mul_1_r;reflexivity. }
rewrite Pow in Size;injection Size as <-;set(size:=2^d) in *.
assert(Cap:1<=size<=2^58) by(unfold size;split;[pose proof(N.pow_nonzero 2 d ltac:(discriminate));lia|apply N.pow_le_mono_r;lia]).
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Sz:has_word b(strlit "size")(n2w size)) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as(vs & pc & ls & sh & val & z & last & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP] in Args;rewrite(scaled_chunk_eval b (loc "size")size Sz) in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(C:code b=guest_table),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w(size*32)) val C eq_refl Call) as(base & Ptr & Space & Limit & -> & Mem & _) end.
change(heap_ptr_at s base) in Ptr;unfold heap_ptr_at in H,Ptr;rewrite H in Ptr;injection Ptr as <-.
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by(change(dimword 64) with 18446744073709551616;change(2^58) with 288230376151711744 in Cap;lia).
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x) in * end.
assert(Bu:has_word u(strlit "buf")hp) by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Su:has_word u(strlit "size")(n2w size)) by(unfold u,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ou:has_word u(strlit "out")out) by(unfold u,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O).
assert(Nu:has_word u(strlit "n")(n2w n)) by(unfold u,b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nw).
pose proof(w2n_lt(heap_next hp(n2w(size*32)))) as Dim.
pose proof(filled_merkle_buffer u last hp out n size ret (eq_trans(evaluate_code_invariant _ _ _ _ Call)C) Bu Su Nu Ou Cap Nfit ltac:(lia) Room Tail) as Kept.
intros a P Q;change(memory last a=memory s a);rewrite(Kept a (or_introl P) Q);exact(f_equal(fun m=>m a)Mem).
Qed.
End Qz670.

Module Qz671.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Import Qz662 Qz663.
Import Qz664 Qz669 Qz2f2 Qz3ab.
Import Qz66a.
Import Qz66e Qz66f Qz66d.
Import Qz670.
Lemma returning_read_binding {F}(s t:state 64 F) k f args tail ret (post:panSem.v 64->Prop):
code s=guest_table ->arithmetic_reader 2 f=true ->
(forall vs pc ls sh result z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code guest_table f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->post result) ->
evaluate(DecCall k One f args tail,s)=(Some(panSem.Return ret),t) ->
exists val (b fin:state 64 F),post val /\code b=guest_table /\locals b=locals s |+(k,val) /\
memory_globals b=memory_globals s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros C Read CallSpec E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & L & Call & Tail & ->).
rewrite C in L;pose proof(CallSpec vs pc ls sh val z Args L Call) as P.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 2 f Read vs pc ls sh L en z _ C Call) as Data end.
lazymatch type of Tail with evaluate(_,?b)=_=>exists val,b,fin end.
split;[exact P|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)|];split;[reflexivity|];split;[exact Data|];split;[exact Tail|reflexivity].
Qed.
Definition merkle_n_guard:=Cmp Equal(loc "n")(panLang.Const(n2w 0)).
Definition copy_zero_hash:=discard "memcpy"[loc "out";Op Add[Var Global(strlit "zero_hashes");scaled_chunk(loc "target")];panLang.Const(n2w 32)].
Definition zero_root:=Seq copy_zero_hash(panLang.Return(panLang.Const(n2w 0))).
Definition mark_layers:=DecCall(strlit "mark")One(strlit "heap_mark")[]reserve_layers.
Definition choose_merkle:=Seq(If merkle_n_guard zero_root panLang.Skip) mark_layers.
Lemma chosen_merkle_frame {F}(s t:state 64 F) hp out n d ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->
w2n out+32<=dimword 64 ->evaluate(choose_merkle,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw D Nfit Top Room E;destruct(return_path_split _ zero_root _ s t ret eq_refl E) as[Copy|Mark].
- destruct(returning_sequence copy_zero_hash _ _ _ _ eq_refl Copy) as(u & W & R).
rewrite(return_zero_state _ _ _ R);intros a _ Outside;refine(Qz422.copy_call_range s u (loc "out") _ (panLang.Const(n2w 32)) out 32 C O eq_refl ltac:(vm_compute;reflexivity) Room W a Outside).
- destruct(returning_read_binding s t (strlit "mark")(strlit "heap_mark")[] reserve_layers ret (fun _=>True) C
ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I) Mark) as(v & b & fin & _ & Cb & L & Data & Tail & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:has_word b(strlit "out")out) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:has_word b(strlit "n")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:has_word b(strlit "dn")(n2w d)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact D).
pose proof(reserve_merkle_frame b fin hp out n d ret Cb Hb Fit Ob Nb Db Nfit Top Room Tail) as W.
intros a Gap Outside;rewrite End,(W a Gap Outside),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End Qz671.

Module Qz672.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Import Qz662 Qz663.
Import Qz664 Qz669 Qz2f2 Qz3ab.
Import Qz66a.
Import Qz66e Qz66f Qz66d.
Import Qz670.
Import Qz671.
Definition choose_capacity:=DecCall(strlit "target")One(strlit "max")[loc "dl";loc "dn"]choose_merkle.
Definition leaf_depth:=DecCall(strlit "dn")One(strlit "ceil_log2")[loc "n"]choose_capacity.
Definition count_depth n (v:panSem.v 64):=exists d,v=ValWord(n2w d) /\d<=58 /\n<=2^d.
Lemma depth_call {F}(s:state 64 F) n vs pc ls sh ret z:code s=guest_table ->
has_word s(strlit "n")(n2w n) ->n<=2^58 ->extra.OPT_MMAP(eval s)[loc "n"]=Some vs ->
lookup_code guest_table(strlit "ceil_log2")vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) ->count_depth n ret.
Proof.
intros C Nw Cap Args L Run;cbn [extra.OPT_MMAP eval loc] in Args;rewrite Nw in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ceil_log2")=Some([(strlit "n",One)],(function_body guestFn_ceil_log2,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(merkle_log_width en z n ret Cap eq_refl Run) as(d & Val & Size & Low & _) end.
exists d;auto.
Qed.
Lemma merkle_capacity_frame {F}(s t:state 64 F) hp out n d ret:code s=guest_table ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "dn")(n2w d) ->
n<=2^d ->d<=58 ->w2n out+32<=dimword 64 ->evaluate(choose_capacity,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw D Low Top Room E.
destruct(returning_read_binding s t (strlit "target")(strlit "max")[loc "dl";loc "dn"] choose_merkle ret (fun _=>True) C
ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I) E) as(v & b & fin & _ & Cb & L & Data & Tail & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:has_word b(strlit "out")out) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:has_word b(strlit "n")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:has_word b(strlit "dn")(n2w d)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact D).
pose proof(chosen_merkle_frame b fin hp out n d ret Cb Hb Fit Ob Nb Db Low Top Room Tail) as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
Lemma merkle_leaf_depth_frame {F}(s t:state 64 F) hp out n ret:code s=guest_table ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<=2^58 ->w2n out+32<=dimword 64 ->evaluate(leaf_depth,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw Bound Room E.
destruct(returning_read_binding s t (strlit "dn")(strlit "ceil_log2")[loc "n"] choose_capacity ret (count_depth n) C
ltac:(vm_compute;reflexivity) (fun vs pc ls sh v z=>depth_call s n vs pc ls sh v z C Nw Bound) E) as(v & b & fin & (d & -> & Top & Low) & Cb & L & Data & Tail & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:has_word b(strlit "out")out) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:has_word b(strlit "n")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:has_word b(strlit "dn")(n2w d)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(merkle_capacity_frame b fin hp out n d ret Cb Hb Fit Ob Nb Db Low Top Room Tail) as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
Theorem merkleize_output_frame {F}(s t:state 64 F) hp out n ret:code s=guest_table ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->
n<=2^58 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_merkleize,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw Bound Room E.
destruct(returning_read_binding s t (strlit "dl")(strlit "ceil_log2")[loc "limit"] leaf_depth ret (fun _=>True) C
ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I) E) as(v & b & fin & _ & Cb & L & Data & Tail & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:has_word b(strlit "out")out) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:has_word b(strlit "n")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nw).
pose proof(merkle_leaf_depth_frame b fin hp out n ret Cb Hb Fit Ob Nb Bound Room Tail) as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End Qz672.

Module Qz673.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
End Qz673.

Module Qz674.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz661 Qz660 Qz634 Qze2 Qz666.
Import Qz672 Qz670 Qz464 Qz5d5 Qz350 Qz673.
Definition merkle_site:=invokes_name(strlit "merkleize").
Example merkle_outside_heap_writers:forallb(excluded_entry merkle_site Qz5d5.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma merkle_call_frame {F}(s t:state 64 F) data count limit dest hp out n:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s dest=Some(ValWord out) ->
eval s count=Some(ValWord(n2w n)) ->n<=2^58 ->w2n out+32<=dimword 64 ->
evaluate(discard "merkleize"[data;count;limit;dest],s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros C H Fit O Nw Bound Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s data),(eval s limit);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "merkleize")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit",One);(strlit "out",One)],(function_body guestFn_merkleize,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(merkleize_output_frame en z hp out n rv C H Fit _ _ Bound Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz674.

Module Qz675.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call verify_call.
End Qz675.

Module Qz676.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Import Qz662 Qz663.
Import Qz664 Qz669 Qz2f2.
Import Qz22 Qz23 Qz66a Qz3ab.
Definition progressive_position {F}(s:state 64 F) base n k x:=
fields s base(n2w k)(n2w(4^k)) /\has_word s off(n2w x) /\has_word s(strlit "n")(n2w n) /\
4^k=3*x+1 /\ k<=17 /\ x<=4*n+1.
Lemma progressive_active n k x:n<=2^32 ->4^k=3*x+1 ->x<n -> k<17.
Proof.
intros Cap Eq X;destruct(N.lt_ge_cases k 17) as[L|H];[exact L|].
assert(P:4^17<=4^k) by(apply N.pow_le_mono_r;lia).
change(4^17) with 17179869184 in P;change(2^32) with 4294967296 in Cap;lia.
Qed.
Lemma bump_position {F}(s t:state 64 F) base n k x:n<=2^32 ->x<n ->progressive_position s base n k x ->
evaluate(bump,s)=(None,t) ->progressive_position t base n (k+1)(x+4^k).
Proof.
intros Cap Inside (Fields & Off & Nw & Rel & Top & Bound) E;pose proof(bump_fields s t _ _ _ Fields E) as New.
assert(K:k<17) by(exact(progressive_active n k x Cap Rel Inside)).
destruct Fields as(B & Key & Size).
assert(Sh:word_lsl(n2w(4^k):word 64)2=n2w(4^(k+1))).
{ rewrite WORD_MUL_LSL,word_mul_n2w,N.pow_add_r;change(2^2) with 4;change(4^1) with 4;rewrite N.mul_comm;reflexivity. }
rewrite word_add_n2w,Sh in New.
change(evaluate(Seq(Assign Local off (Op Add[Var Local off;Var Local szname]))(Seq(Assign Local szname(panLang.Shift ast.Lsl(Var Local szname)(panLang.Const(n2w 2))))(Assign Local kname(increment kname(n2w 1)))),s)=(None,t)) in E.
destruct(seq_done _ _ _ _ E) as(a & First & Tail);destruct(local_assignment _ _ _ _ First) as(val & V & L).
change(eval s(add_locals "off" "size")=Some val) in V;rewrite(add_locals_eval s "off" "size" (n2w x)(n2w(4^k)) Off Size),word_add_n2w in V;injection V as <-.
split;[exact New|];split.
- unfold has_word;lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(framed_sound off p eq_refl _ _ _ Tail Logic.I) end;rewrite L,FLOOKUP_UPDATE;reflexivity.
- split;[unfold has_word;lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(framed_sound (strlit "n") p eq_refl _ _ _ Tail Logic.I) end;rewrite L,FLOOKUP_UPDATE;exact Nw|].
rewrite N.pow_add_r;change(4^1) with 4;repeat split;lia.
Qed.
Lemma progressive_position_locals {F}(s t:state 64 F) base n k x:
(forall key,key<>cnt ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->
progressive_position s base n k x ->progressive_position t base n k x.
Proof.
intros L(Fs & X & Nw & Rest);split;[exact(fields_at_lookup _ _ _ _ _ L Fs)|];unfold has_word;rewrite !L by discriminate;auto.
Qed.
Lemma count_within_remaining {F}(s t:state 64 F) width rem:
has_word s szname(n2w width) ->has_word s cnt(n2w rem) ->width<dimword 64 ->rem<dimword 64 ->
evaluate(count_guard,s)=(None,t) ->exists take,has_word t cnt(n2w take) /\take<=rem.
Proof.
intros S C Fit Small E;change(evaluate(If(Cmp Lower (Var Local szname)(Var Local cnt))(Assign Local cnt(Var Local szname))panLang.Skip,s)=(None,t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite S,C in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small in E by lia.
destruct(N.ltb_spec width rem) as[L|H].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
destruct(local_assignment _ _ _ _ E) as(v & V & Bind);change(has_word s szname(n2w width)) in S.
change(FLOOKUP(locals s)szname=Some v) in V;unfold has_word in S;rewrite S in V;injection V as <-.
exists width;split;[unfold has_word;rewrite Bind,FLOOKUP_UPDATE;reflexivity|lia].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E;rewrite evaluate_eqn in E;injection E as <-;exists rem;split;[exact C|lia].
Qed.
End Qz676.

Module Qz677.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz661 Qz660 Qz634 Qze2 Qz666.
Import Qz672 Qz670 Qz464 Qz5d5 Qz350 Qz673.
Import Qz674 Qz675.
Import Qz676 Qz23.
Lemma build_loop_merkle_floor {F}(s u:state 64 F) low:
code s=guest_table ->allocated_through low(globals s) ->reached build_loop s subtree u ->allocated_through low(globals u).
Proof.
intros C Floor Path;refine(runtime_heap_floor build_loop s low C _ merkle_site merkle_outside_heap_writers eq_refl eq_refl Floor subtree u Path eq_refl).
intros q z args Site Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) build_loop s q z C eq_refl Site) as No.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate No.
Qed.
Lemma subtree_build_frame {F}(origin s t:state 64 F) rootsbuf n k x a:
mapped origin ->allocated_through(w2n a+8)(globals origin) ->reached build_loop origin build_body s ->
n<=2^32 ->x<n ->progressive_position s rootsbuf n k x ->
w2n a+8<=w2n rootsbuf ->w2n rootsbuf+768<=dimword 64 ->
evaluate(build_body,s)=(None,t) ->
progressive_position t rootsbuf n (k+1)(x+4^k) /\memory t a=memory s a.
Proof.
intros M Floor Site Cap Inside Pos Old Fit E;pose proof(path_mapped _ _ _ _ M Site) as Ms.
destruct Pos as(Fs & X & Nw & Rel & Top & Bound);pose proof(progressive_active n k x Cap Rel Inside) as Active.
assert(NatFit:n<dimword 64 /\x<dimword 64 /\4^k<dimword 64) by(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Cap;lia).
rewrite build_shape in E,Site;destruct(normal_decl _ _ _ _ _ _ E) as(count & fin & Val & Run & ->).
assert(cntval:count=ValWord(n2w(n-x))).
{ change(eval s(Op Sub[loc "n";loc "off"])=Some count) in Val;cbn [eval loc extra.OPT_MMAP] in Val;unfold off in X;rewrite Nw,X in Val.
change(Some(ValWord((n2w n:word 64)-n2w x)%w)=Some count) in Val;rewrite <-n2w_sub in Val by lia;congruence. }
subst count;set(b:=set_var cnt(ValWord(n2w(n-x)))s) in *.
assert(At:reached build_loop origin (Seq count_guard(Seq subtree bump)) b) by(eapply reached_child;[exact Site|apply dec_run;[exact Val|reflexivity]]).
destruct(seq_done _ _ _ _ Run) as(u & Guard & Pair);destruct(seq_done _ _ _ _ Pair) as(v & Merkle & Bump).
assert(Bpos:progressive_position b rootsbuf n k x).
{ apply(progressive_position_locals s);[intros key Ne;unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Fs(conj X(conj Nw(conj Rel(conj Top Bound)))))]. }
assert(Kc:has_word b cnt(n2w(n-x))) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clamp_count b u Guard) as(sz & _ & Keep & _);pose proof(progressive_position_locals b u _ _ _ _ Keep Bpos) as Upos.
destruct(count_within_remaining b u (4^k)(n-x) (proj2(proj2(proj1 Bpos))) Kc ltac:(lia) ltac:(lia) Guard) as(take & Take & Fits).
assert(Here:reached build_loop origin subtree u) by(eapply reached_child;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Guard)]|apply seq_left_run]).
destruct(build_loop_merkle_floor origin u _ (proj1 M) Floor Here) as(hp & Heap & Low & High).
assert(Addr:eval u slot_expr=Some(ValWord(rootsbuf+n2w(k*32))%w)).
{ change(eval u(indexed_address roots kname 32)=Some(ValWord(rootsbuf+n2w(k*32))%w));rewrite(indexed_eval u _ _ _ _ 32 (proj1(proj1 Upos))(proj1(proj2(proj1 Upos))));unfold indexed_word;rewrite word_mul_n2w;reflexivity. }
assert(Slot:w2n(rootsbuf+n2w(k*32))%w=w2n rootsbuf+k*32) by(apply frame_slot_offset;lia).
pose proof(merkle_call_frame u v build_ptr (Var Local cnt)(Var Local szname)slot_expr hp (rootsbuf+n2w(k*32))%w take (path_code _ _ (proj1 M) _ _ Here)
Heap High Addr Take ltac:(change(2^58) with 288230376151711744;change(2^32) with 4294967296 in Cap;lia) ltac:(rewrite Slot;lia) Merkle) as MerkleFrame.
pose proof(proj1(discard_done _ _ _ _ Merkle)) as Lu.
assert(Vpos:progressive_position v rootsbuf n k x) by(apply(progressive_position_locals u);[intros;rewrite Lu;reflexivity|exact Upos]).
pose proof(bump_position v fin rootsbuf n k x Cap Inside Vpos Bump) as Final.
split.
- eapply(progressive_position_locals fin);[intros key Ne;apply leave_other_local;congruence|exact Final].
- change(memory fin a=memory s a).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2) bump eq_refl v fin _ (eq_trans(evaluate_code_invariant _ _ _ _ Merkle)(path_code _ _ (proj1 M) _ _ Here)) Bump) as Db.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2) count_guard eq_refl b u _ (proj1 Ms) Guard) as Dg.
assert(Below:w2n a+8<=w2n(rootsbuf+n2w(k*32))%w) by(rewrite Slot;lia).
rewrite(f_equal fst Db:memory fin=memory v),(MerkleFrame a Low (or_introl Below)),(f_equal fst Dg:memory u=memory b);reflexivity.
Qed.
End Qz677.

Module Qz678.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz661 Qz660 Qz634 Qze2 Qz666.
Import Qz672 Qz670 Qz464 Qz5d5 Qz350 Qz673.
Import Qz674 Qz675.
Import Qz676 Qz23.
Import Qz677.
Theorem progressive_build_frame {F}(s t:state 64 F) rootsbuf n a:
mapped s ->allocated_through(w2n a+8)(globals s) ->n<=2^32 ->progressive_position s rootsbuf n 0 0 ->
w2n a+8<=w2n rootsbuf ->w2n rootsbuf+768<=dimword 64 ->evaluate(build_loop,s)=(None,t) ->
memory t a=memory s a /\exists k x,progressive_position t rootsbuf n k x.
Proof.
intros M Floor Bound Init Old Room Run.
assert(A:forall fuel st k x,clock st=fuel ->reached build_loop s build_loop st ->progressive_position st rootsbuf n k x ->
evaluate(build_loop,st)=(None,t) ->memory t a=memory st a /\exists k2 x2,progressive_position t rootsbuf n k2 x2).
{ induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0);intros st k x <- Site Inv E.
change(evaluate(While outer_guard build_body,st)=(None,t)) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st outer_guard) as[[[w]| | ]|] eqn:G;try discriminate E;destruct(negb _) eqn:On.
2:{ injection E as <-;split;[reflexivity|exists k,x;exact Inv]. }
assert(Nz:w<>n2w 0) by(intro Eq;subst;discriminate On).
destruct(clock st=?0) eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
destruct(evaluate(build_body,dec_clock st)) as[[r|]z] eqn:Step in E.
- pose proof(byte_flow_sound build_body eq_refl _ _ _ Step) as Dec;destruct r;try discriminate;contradiction.
- destruct(lower_true st off (loc "n") w G Nz) as(i & hi & X & Nw & Less).
destruct Inv as(Fs & Ix & Nn & Equation & K & B).
unfold has_word in X,Ix;rewrite Ix in X;injection X as <-.
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord hi)) in Nw;unfold has_word in Nn;rewrite Nn in Nw;injection Nw as <-.
rewrite !w2n_n2w,!N.mod_small in Less by(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Bound;lia).
assert(BodyAt:reached build_loop s build_body(dec_clock st)) by(eapply reached_child;[exact Site|apply(while_body_run outer_guard build_body st w G Nz Time)]).
assert(Pos:progressive_position (dec_clock st) rootsbuf n k x) by(exact(conj Fs(conj Ix(conj Nn(conj Equation(conj K B)))))).
destruct(subtree_build_frame s (dec_clock st) z rootsbuf n k x a M Floor BodyAt Bound Less Pos Old Room Step) as(Next & Cell).
assert(Back:reached build_loop s build_loop z) by(eapply reached_child;[exact Site|apply(while_next_run outer_guard build_body st w None z G Nz Time Step (or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step) as Spent;change(clock z<=clock st-1) in Spent.
destruct(IH(clock z) ltac:(lia) z (k+1)(x+4^k) eq_refl Back Next E) as(End & Final);split;[exact(eq_trans End Cell)|exact Final]. }
exact(A (clock s) s 0 0 eq_refl (reached_root _ _) Init Run).
Qed.
End Qz678.

Module Qz679.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz661 Qz660 Qz634 Qze2 Qz666.
Import Qz672 Qz670 Qz464 Qz5d5 Qz350 Qz673.
Import Qz674 Qz675.
Definition payload_root_merge:=discard "merkleize"[loc "ch";panLang.Const(n2w 4);panLang.Const(n2w 4);loc "out"].
Definition release_payload_mark:=discard "heap_release"[loc "mark"].
Definition finish_payload_root:=Seq payload_root_merge(Seq release_payload_mark(panLang.Return(panLang.Const(n2w 0)))).


Lemma release_mark_memory {F}(s t:state 64 F):code s=guest_table ->
evaluate(release_payload_mark,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One))) by(vm_compute;reflexivity).
rewrite C in L;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ Fn L) as ->.
destruct(returning_sequence (Assign Global(strlit "heap_ptr")(loc "m")) _ _ _ _ eq_refl Run) as(u & Store & Ret).
rewrite(return_zero_state _ _ _ Ret);rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;destruct(eval _ _) in Store;[destruct(is_valid_value _ _ _ _) in Store|];try discriminate Store;injection Store as <-;reflexivity.
Qed.
End Qz679.

Module Qz67a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Import Qz662 Qz663.
Import Qz669 Qz2f2 Qz3ab.

Import Qz66e Qz66f Qz66d.
Import Qz670.
Import Qz17 Qz23 Qz664 Qz66a Qz679.
Definition accumulator_fold:=discard "sha256_pair"[slot_expr;loc "acc";loc "acc"].
Definition accumulator_clear:=dynamic_clear(loc "acc")(panLang.Const(n2w 32)).
Definition accumulator_copy:=discard "memcpy"[loc "out";loc "acc";panLang.Const(n2w 32)].
Lemma accumulator_fold_range {F}(s t:state 64 F) acc:code s=guest_table ->has_word s(strlit "acc")acc ->
w2n acc+32<=dimword 64 ->evaluate(fold_loop,s)=(None,t) ->unchanged_around_bytes s t(w2n acc)32.
Proof.
intros Code Ac Room E a Sep;set(P:=fun x:state 64 F=>code x=guest_table /\has_word x(strlit "acc")acc /\memory x a=memory s a).
assert(R:P t).
{ refine(normal_guarded_while P fold_guard (Seq(subtract_one kname) accumulator_fold) eq_refl _ s t (conj Code(conj Ac eq_refl)) E).
intros x u w (C & A & M) _ _ Run;destruct(seq_done _ _ _ _ Run) as(z & Dec & Hash).
assert(Az:has_word z(strlit "acc")acc) by(unfold has_word;rewrite(framed_sound(strlit "acc")(subtract_one kname)eq_refl _ _ _ Dec Logic.I);exact A).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Dec)C) as Cz.
pose proof(sha_pair_call_frame z u slot_expr (loc "acc")(loc "acc") acc Cz Az Room Hash) as W.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cz)|].
split;[unfold has_word;rewrite(proj1(discard_done _ _ _ _ Hash));exact Az|].
rewrite(W a Sep);pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2)(subtract_one kname)eq_refl (dec_clock x) z None C Dec) as Data;
exact(eq_trans(f_equal(fun m=>m a)(f_equal fst Data))M). }
exact(proj2(proj2 R)).
Qed.
Theorem progressive_finish_frame {F}(s t:state 64 F) acc out ret:code s=guest_table ->
has_word s(strlit "acc")acc ->has_word s(strlit "out")out ->w2n acc+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(finish_tree,s)=(Some(panSem.Return ret),t) ->forall a,
(w2n a+8<=w2n acc \/w2n acc+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C A O Fit Room E.
destruct(returning_sequence accumulator_clear _ _ _ _ eq_refl E) as(u & Clear & R1).
destruct(seq_return_after fold_loop _ _ _ _ (fun x z v X=>byte_flow_sound fold_loop eq_refl x z _ X) R1) as(v & Fold & R2).
destruct(returning_sequence accumulator_copy _ _ _ _ eq_refl R2) as(z & Copy & R3).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl R3) as(end_ & Rel & R).
destruct(dynamic_clear_range s u (loc "acc")(panLang.Const(n2w 32)) acc 32 C A eq_refl ltac:(vm_compute;reflexivity) Fit Clear) as(L & _ & W1).
assert(Au:has_word u(strlit "acc")acc) by(unfold has_word;rewrite L;exact A).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C) as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Fold)Cu) as Cv.
pose proof(accumulator_fold_range u v acc Cu Au Fit Fold) as W2.
assert(Ov:has_word v(strlit "out")out) by(unfold has_word;rewrite(framed_sound(strlit "out") fold_loop eq_refl _ _ _ Fold Logic.I),L;exact O).
pose proof(Qz422.copy_call_range v z (loc "out")(loc "acc")(panLang.Const(n2w 32))out 32 Cv Ov eq_refl ltac:(vm_compute;reflexivity) Room Copy) as W3.
intros a S D;rewrite(return_zero_state _ _ _ R);change(memory end_ a=memory s a);rewrite(release_mark_memory z end_ (eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cv) Rel),(W3 a D),(W2 a S);exact(W1 a S).
Qed.
End Qz67a.

Module Qz67b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz464 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz1df Qz422.
Import alignment.
Import Qz662 Qz663.
Import Qz664 Qz669 Qz2f2 Qz3ab.
Import Qz66a.
Import Qz66e Qz66f Qz66d.
Import Qz670.
Lemma hash_allocate_binding {F}(s t:state 64 F) key e tail n hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
heap_ptr_at b(heap_next hp(n2w n)) /\w2n hp+n<=w2n(heap_next hp(n2w n)) /\w2n(heap_next hp(n2w n))<=w2n heap_limit /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small V E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
cbn [extra.OPT_MMAP] in Args;rewrite V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w n) val (proj1 M) eq_refl Call) as(p & Hp & Room & Limit & -> & Mem & Gl) end.
change(heap_ptr_at s p) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(mapped_preserved _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body eq_refl))).
Qed.
Lemma hash_mark_binding {F}(s t:state 64 F) tail hp ret:
mapped s ->heap_ptr_at s hp ->evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),mapped b /\locals b=locals s |+(strlit "mark",ValWord hp) /\memory_globals b=memory_globals s /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(mapped_preserved _ _ _ _ Call M) as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z)) in Call.
rewrite evaluate_eqn in Call;cbn [evaluate_body eval set_locals dec_clock set_clock globals] in Call;unfold heap_ptr_at in H;rewrite H in Call.
destruct(_<=?_) in Call;[injection Call as <- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|reflexivity].
Qed.
End Qz67b.

Module Qz67c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz661 Qz660 Qz634 Qze2 Qz666.
Import Qz672 Qz464 Qz5d5 Qz350 Qz673.
Import Qz674 Qz675.
Import Qz676 Qz23.
Import Qz678 Qz67a Qz67b Qz670.
Definition start_progressive:=Dec kname One(panLang.Const(n2w 0))(Dec off One(panLang.Const(n2w 0))
(Dec szname One(panLang.Const(n2w 1))(Seq build_loop finish_tree))).
Lemma progressive_initialized_frame {F}(s t:state 64 F) rootsbuf acc out hp n ret:
mapped s ->has_word s roots rootsbuf ->has_word s(strlit "acc")acc ->has_word s(strlit "out")out ->
has_word s(strlit "n")(n2w n) ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->n<=2^32 ->
w2n rootsbuf+768<=w2n acc ->w2n acc+32<=w2n hp ->w2n out+32<=dimword 64 ->
evaluate(start_progressive,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t rootsbuf out.
Proof.
intros M B A O Nw Heap Limit Cap Roots Acc Room E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v1 & f1 & [= <-] & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as(v2 & f2 & [= <-] & R2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R2) as(v3 & f3 & [= <-] & R3 & ->).
destruct(seq_return_after build_loop _ _ _ _ (fun x z v X=>byte_flow_sound build_loop eq_refl x z _ X) R3) as(u & Loop & Finish).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Init:progressive_position b rootsbuf n 0 0).
{ unfold progressive_position,fields;repeat split;try lia;unfold b,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact B ||exact Nw ||reflexivity. }
assert(Au:has_word u(strlit "acc")acc) by(unfold has_word;rewrite(framed_sound(strlit "acc")build_loop eq_refl _ _ _ Loop Logic.I);unfold b;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact A).
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite(framed_sound(strlit "out")build_loop eq_refl _ _ _ Loop Logic.I);unfold b;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O).
pose proof(w2n_lt hp) as Dim.
pose proof(progressive_finish_frame u f3 acc out ret (eq_trans(evaluate_code_invariant _ _ _ _ Loop)(proj1 M)) Au Ou ltac:(lia) Room Finish) as Done.
intros a Old Outside.
assert(Floor:allocated_through(w2n a+8)(globals b)) by(exists hp;split;[exact Heap|lia]).
destruct(progressive_build_frame b u rootsbuf n a M Floor Cap Init Old ltac:(lia) Loop) as(Keep & _).
assert(Below:w2n a+8<=w2n acc) by lia;change(memory f3 a=memory s a);rewrite(Done a (or_introl Below) Outside);exact Keep.
Qed.
Definition allocate_acc:=DecCall(strlit "acc") One(strlit "alloc")[panLang.Const(n2w 32)]start_progressive.
Definition roots_bytes:exp 64:=Panop Mul[panLang.Const(n2w 24);panLang.Const(n2w 32)].
Definition allocate_roots:=DecCall roots One(strlit "alloc")[roots_bytes]allocate_acc.
Theorem progressive_output_frame {F}(s t:state 64 F) hp out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_merkleize_progressive,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(hash_mark_binding s t allocate_roots hp ret M H E) as(b & fin & Mb & Lb & Db & B & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(hash_allocate_binding b fin roots roots_bytes allocate_acc 768 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity) eq_refl B)
as(c & f & Mc & Lc & MemC & Hc & Size & Lim & Body & EndC).
set(acc:=heap_next hp(n2w 768)) in *.
destruct(hash_allocate_binding c f (strlit "acc")(panLang.Const(n2w 32))start_progressive 32 acc ret Mc Hc Lim ltac:(vm_compute;reflexivity) eq_refl Body)
as(d & last & Md & Ld & MemD & Hd & AcRoom & Hi & Tail & EndD).
assert(Rd:has_word d roots hp) by(unfold has_word;rewrite Ld,Lc,!FLOOKUP_UPDATE;reflexivity).
assert(Ad:has_word d(strlit "acc")acc) by(unfold has_word;rewrite Ld,FLOOKUP_UPDATE;reflexivity).
assert(Od:has_word d(strlit "out")out) by(unfold has_word;rewrite Ld,Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Nd:has_word d(strlit "n")(n2w n)) by(unfold has_word;rewrite Ld,Lc,Lb,!FLOOKUP_UPDATE;exact Nw).
pose proof(progressive_initialized_frame d last hp acc out (heap_next acc(n2w 32)) n ret Md Rd Ad Od Nd Hd Hi Cap Size AcRoom Room Tail) as W.
intros a Old Outside;rewrite End,EndC,EndD,(W a Old Outside),MemD,MemC,(f_equal fst Db:memory b=memory s);reflexivity.
Qed.
End Qz67c.

Module Qz67d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qze2 Qz666.
Import Qz672 Qz670 Qz464 Qz5d5 Qz350 Qz673.
Import Qz674 Qz675.
Import Qz676 Qz23.
Import Qz66d Qz619 Qz660 Qz661 Qz634.
Definition bind_packed tail:=DecCall(strlit "pk")(Comb[One;One])(strlit "pack_bytes")[loc "p";loc "n"]tail.
Lemma returned_packed_chunks {F}(s t:state 64 F) tail hp n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "n")(n2w n) ->n<=2^32 ->evaluate(bind_packed tail,s)=(Some(panSem.Return ret),t) ->
let count:=(n+31)/32 in exists (b fin:state 64 F),mapped b /\
locals b=locals s |+(strlit "pk",panSem.RStruct[ValWord hp;ValWord(n2w count)]) /\
allocated_through(w2n hp)(globals b) /\FLOOKUP(globals b)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\
unchanged_around_bytes s b(w2n hp)(count*32) /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Nw Cap E;cbv zeta;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & L & Run & Tail & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "n")=Some(ValWord(n2w n))) in Nw;rewrite Nw in Args;destruct(eval s(loc "p"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "pack_bytes")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_pack_bytes,Comb[One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x) in * end.
assert(Ne:has_word en(strlit "n")(n2w n)) by(unfold en,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(pack_bytes_output en z hp n val (proj1 M) H Fit Ne ltac:(change(2^32) with 4294967296 in Cap;change(dimword 64) with 18446744073709551616;lia) Run) as(-> & _ & _ & W).
lazymatch type of Tail with evaluate(_,?x)=_=>exists x,fin end;split;[exact(mapped_preserved _ _ _ _ Run M)|];split;[reflexivity|];split.
- refine(credit_check_sound _ (unrelated_heap_floor _) decoder_heap_leaf (decoder_heap_leaf_sound _) (function_body guestFn_pack_bytes) ltac:(vm_compute;reflexivity) en z _ M _ Run Logic.I).
exists hp;split;[exact H|lia].
- split;[|exact(conj W(conj Tail eq_refl))].
destruct length_path_checks as(_ & Entries & _);exact(run_keeps_key _ _ Entries (function_body guestFn_pack_bytes,en)(proj1 M) eq_refl _ _ Run).
Qed.
End Qz67d.

Module Qz67e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qze2 Qz666.
Import Qz672 Qz670 Qz464 Qz5d5 Qz350 Qz673.
Import Qz674 Qz675.
Import Qz676 Qz23.
Import Qz66d Qz619 Qz660 Qz661 Qz634.
Import Qz67d Qz67b.
Definition marked_pack tail:=DecCall(strlit "mark")One(strlit "heap_mark")[](bind_packed tail).
Definition packed_part i:exp 64:=RField i(loc "pk").
Lemma marked_pack_prefix {F}(s t:state 64 F) tail hp out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "n")(n2w n) ->has_word s(strlit "out")out ->n<=2^32 ->
evaluate(marked_pack tail,s)=(Some(panSem.Return ret),t) ->
let count:=(n+31)/32 in exists (b fin:state 64 F) next,mapped b /\w2n hp<=w2n next<=w2n heap_limit /\heap_ptr_at b next /\
eval b(packed_part 1)=Some(ValWord(n2w count)) /\has_word b(strlit "out")out /\has_word b(strlit "n")(n2w n) /\
FLOOKUP(globals b)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\
unchanged_around_bytes s b(w2n hp)(count*32) /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Nw O Cap E;cbv zeta.
destruct(hash_mark_binding s t (bind_packed tail) hp ret M H E) as(c & last & Mc & L & Data & Pack & End).
assert(Hc:heap_ptr_at c hp) by(unfold heap_ptr_at;rewrite(f_equal snd Data:globals c=globals s);exact H).
assert(Nc:has_word c(strlit "n")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Nw).
destruct(returned_packed_chunks c last tail hp n ret Mc Hc Fit Nc Cap Pack) as(b & fin & Mb & Lb & (next & Hn & Size) & Sc & W & Body & End2).
exists b,fin,next;split;[exact Mb|];split;[exact Size|];split;[exact Hn|];split.
- cbn [packed_part eval loc];rewrite Lb,FLOOKUP_UPDATE;reflexivity.
- split;[unfold has_word;rewrite Lb,L,!FLOOKUP_UPDATE;exact O|];split;[unfold has_word;rewrite Lb,FLOOKUP_UPDATE;exact Nc|].
split;[rewrite Sc,(f_equal snd Data:globals c=globals s);reflexivity|];split;[intros a Sep;rewrite(W a Sep),(f_equal fst Data:memory c=memory s);reflexivity|].
exact(conj Body(eq_trans End End2)).
Qed.
End Qz67e.

Module Qz67f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3.
Import Qz5f4 Qza8.

Import Qz5f5 Qz5f6 Qz5f7 Qz1e0.
Import Qz2c1 Qzc0.
Import Qz5f8.
Import Qz3b0.
Import Qz5f9 Qz2c0.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz5fa Qz270.
Import Qz163 Qz505 Qza2 Qz32e Qz331 Qz332.

Import Qz8b Qz96 Qzc0.
Import Qz76 Qz5fc Qz5fd Qz5e5.
Import Qz5fe Qz5cd.
Import Qz5ff Qz99.
Import Qz602 Qz603 Qz1ba Qzd6.
Import Qz604 Qz605 Qz601.
Import Qz607.
Import Qz60c Qz60d.
Import Qz60e.
Import Qz60f.
Import Qz611 Qz610.
Import Qz612.
Import Qz613 Qz608.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz614 Qz615 Qz139 Qz19 Qz16e.
Import Qz62a Qz626 Qz62b Qz61d.
Import Qz62c Qz62e Qz62d Qz1c5.
Import Qz62f Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qz630 Qz635 Qz636 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459.
Import Qz65c Qz65f Qz637 Qz65d Qz65e Qz5d7 Qz5d6 Qz633 Qz5d8 Qz30a Qz307 Qz308 Qz306.
Import Qz660 Qz634 Qze2.
Import Qz672 Qz464 Qz5d5 Qz350 Qz673.
Import Qz674 Qz675.
Import Qz676 Qz23.
Import Qz67c Qz670 Qz666 Qz661.
Import Qz662 Qz67e Qz67d Qz664 Qz679.
Definition packed_merge limit:=discard "merkleize"[packed_part 0;packed_part 1;limit;loc "out"].
Definition release_return:=Seq release_payload_mark(panLang.Return(panLang.Const(n2w 0))).
Lemma packed_merge_frame {F}(s t:state 64 F) limit tail hp out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(marked_pack(Seq(packed_merge limit)tail),s)=(Some(panSem.Return ret),t) ->
exists (u fin:state 64 F),mapped u /\has_word u(strlit "out")out /\has_word u(strlit "n")(n2w n) /\
FLOOKUP(globals u)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\
new_merkle_frame s u hp out /\evaluate(tail,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit O Nw Cap Room E;destruct(marked_pack_prefix s t _ hp out n ret M H Fit Nw O Cap E)
as(b & fin & next & Mb & Range & Hn & Count & Ob & Nb & Sc & Tmp & Body & End).
destruct(returning_sequence (packed_merge limit) _ _ _ _ eq_refl Body) as(u & Merge & Tail).
pose proof(merkle_call_frame b u (packed_part 0)(packed_part 1)limit(loc "out") next out ((n+31)/32)
(proj1 Mb) Hn (proj2 Range) Ob Count ltac:(change(2^32) with 4294967296 in Cap;change(2^58) with 288230376151711744;lia) Room Merge) as W.
pose proof(proj1(discard_done _ _ _ _ Merge)) as L.
exists u,fin;split;[exact(mapped_preserved _ _ _ _ Merge Mb)|];split;[unfold has_word;rewrite L;exact Ob|];split;[unfold has_word;rewrite L;exact Nb|].
split;[destruct length_path_checks as(_ & Entries & _);rewrite(run_keeps_key _ _ Entries (packed_merge limit,b)(proj1 Mb) eq_refl _ _ Merge);exact Sc|].
split;[intros a Old Outside;rewrite(W a ltac:(lia) Outside);apply Tmp;left;exact Old|exact(conj Tail End)].
Qed.
Theorem byte_vector_frame {F}(s t:state 64 F) hp out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_bytes_vector,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(N.le_gt_cases n 32) as[Small|Large].
- intros a _ Outside;exact(short_vector_output s t n out ret (proj1 M) O Nw Small Room E a Outside).
- change(evaluate(Seq(If chunk_guard(padded_chunk(loc "n"))panLang.Skip)long_vector,s)=(Some(panSem.Return ret),t)) in E.
assert(Test:eval s chunk_guard=Some(ValWord(n2w 0))).
{ cbn [chunk_guard eval loc];rewrite Nw;cbn [ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 32:word 64)) with 32.
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Cap;lia).
assert(B:(32 <? n)=true) by(apply N.ltb_lt;lia);rewrite B;reflexivity. }
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
rewrite Test in E;change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in E;rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E.
destruct(packed_merge_frame s t (packed_part 1) release_return hp out n ret M H Fit O Nw Cap Room E) as(u & fin & Mu & _ & _ & _ & W & Tail & End).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail) as(z & Rel & R).
intros a Old Outside;rewrite End,(return_zero_state _ _ _ R);change(memory z a=memory s a);rewrite(release_mark_memory u z (proj1 Mu) Rel);exact(W a Old Outside).
Qed.
End Qz67f.
