From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0007 ProofBatch0024 ProofBatch0025 ProofBatch0014 ProofBatch0011 ProofBatch0002 ProofBatch0023 ProofBatch0029 ProofBatch0006 ProofBatch0003 ProofBatch0036 ProofBatch0028 ProofBatch0005 ProofBatch0027 ProofBatch0012 ProofBatch0021 ProofBatch0032 ProofBatch0010 ProofBatch0037 ProofBatch0038 ProofBatch0022 ProofBatch0039 ProofBatch0041 ProofBatch0034 ProofBatch0042 ProofBatch0040 ProofBatch0020 ProofBatch0001 ProofBatch0015 ProofBatch0009 ProofBatch0016 ProofBatch0017 ProofBatch0019 ProofBatch0026 ProofBatch0008 ProofBatch0013 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0035.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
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
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src.list Require extra.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.HOL.src Require option.

Module Qz800.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz454 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz170 Qz414.
Import alignment.
Import Qz7ea Qz7eb.
Import Qz7ec Qz72f Qz2af Qz35d.
Import Qz7ef.
Import Qz7f3 Qz7f4 Qz7f2.
Import Qz7f5.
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
rewrite(proj1 M) in Look;pose proof(Qz171.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(mapped_preserved _ _ _ _ Call M) as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z)) in Call.
rewrite evaluate_eqn in Call;cbn [evaluate_body eval set_locals dec_clock set_clock globals] in Call;unfold heap_ptr_at in H;rewrite H in Call.
destruct(_<=?_) in Call;[injection Call as <- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|reflexivity].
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
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e9 Qz7e8 Qz7c2 Qzaa Qz7ee.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7f9 Qz7fa.
Import Qz7fb Qz1d.
Import Qz7fd Qz7ff Qz800 Qz7f5.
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
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qzaa Qz7ee.
Import Qz7f7 Qz7f5 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7f9 Qz7fa.
Import Qz7fb Qz1d.
Import Qz7f2 Qz7a7 Qz7e8 Qz7e9 Qz7c2.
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
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qzaa Qz7ee.
Import Qz7f7 Qz7f5 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7f9 Qz7fa.
Import Qz7fb Qz1d.
Import Qz7f2 Qz7a7 Qz7e8 Qz7e9 Qz7c2.
Import Qz802 Qz800.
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
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7f9 Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7f5 Qz7ee Qz7e9.
Import Qz7ea Qz803 Qz802 Qz7ec Qz7fe.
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
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7f9 Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz804 Qz7ec Qz7f5.
Lemma hash_u64_call {F}(s t:state 64 F) src dest out:code s=guest_table ->eval s dest=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard "htr_u64_at"[src;dest],s)=(None,t) ->unchanged_around_bytes s t(w2n out)32.
Proof.
intros C O Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htr_u64_at")=Some([(strlit "p",One);(strlit "out",One)],(function_body guestFn_htr_u64_at,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(htr_u64_output en z out rv C _ Room Run) end.
unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma hash_vector_call {F}(s t:state 64 F) src byte_count dest hp out n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s dest=Some(ValWord out) ->eval s byte_count=Some(ValWord(n2w n)) ->
n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(discard "htr_bytes_vector"[src;byte_count;dest],s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htr_bytes_vector")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_htr_bytes_vector,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(byte_vector_frame en z hp out n rv M H Fit _ _ Cap Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition chunk_offset (width:N)(dst:exp 64):=match fixed_offset(strlit "ch")dst with Some off=>off+32<=?width |None=>false end.
Lemma chunk_address {F}(s:state 64 F) (ptr a:word 64) width e:has_word s(strlit "ch")ptr ->w2n ptr+width<=dimword 64 ->
w2n a+8<=w2n ptr ->chunk_offset width e=true ->exists dst,eval s e=Some(ValWord dst) /\w2n a+8<=w2n dst /\w2n dst+32<=dimword 64.
Proof.
intros Ch Room Old;unfold chunk_offset;destruct(fixed_offset _ _) as[k|] eqn:K;[|discriminate];intro Test;apply N.leb_le in Test.
exists(ptr+n2w k)%w;split;[exact(fixed_address _ _ _ _ _ K Ch)|rewrite frame_slot_offset by lia;lia].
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
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Inductive hash_field:=WordField (src dst:exp 64)|VectorField(src:exp 64)(len:word 64)(dst:exp 64)|CopyField(src dst:exp 64).
Definition emit_field op:=match op with
|WordField src dst=>discard "htr_u64_at"[src;dst]
|VectorField src len dst=>discard "htr_bytes_vector"[src;panLang.Const len;dst]
|CopyField src dst=>discard "memcpy"[dst;src;panLang.Const(n2w 32)] end.
Definition field_fits width op:=match op with
|WordField _ dst|CopyField _ dst=>chunk_offset width dst
|VectorField _ len dst=>(w2n len<=?2^32) &&chunk_offset width dst end.
Definition fixed_field_mark p:=invokes_name(strlit "htr_u64_at")p || invokes_name(strlit "htr_bytes_vector")p ||
invokes_name(strlit "memcpy")p || merkle_site p.
Example field_writers_excluded:forallb(excluded_entry fixed_field_mark Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example field_observed op:fixed_field_mark(emit_field op)=true.
Proof. destruct op;reflexivity. Qed.
Lemma field_frame {F}(s t:state 64 F) hp ch a width op:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n a+8<=w2n hp ->
has_word s(strlit "ch")ch ->w2n ch+width<=dimword 64 ->w2n a+8<=w2n ch ->
field_fits width op=true ->evaluate(emit_field op,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M H Limit Heap Ch Room Old;destruct op as[src dst|src len dst|src dst];cbn [field_fits];intros Good E.
- destruct(chunk_address s ch a width dst Ch Room Old Good) as(p & D & Below & Fit);exact(hash_u64_call s t src dst p (proj1 M) D Fit E a (or_introl Below)).
- apply andb_true_iff in Good as(Cap & Offset);apply N.leb_le in Cap;destruct(chunk_address s ch a width dst Ch Room Old Offset) as(p & D & Below & Fit).
exact(hash_vector_call s t src (panLang.Const len) dst hp p (w2n len) M H Limit D ltac:(rewrite n2w_w2n;reflexivity) Cap Fit E a Heap (or_introl Below)).
- destruct(chunk_address s ch a width dst Ch Room Old Good) as(p & D & Below & Fit).
exact(Qz414.copy_call_range s t dst src (panLang.Const(n2w 32)) p 32 (proj1 M) D eq_refl ltac:(vm_compute;reflexivity) Fit E a (or_introl Below)).
Qed.
Definition fixed_record_merge slots:=discard "merkleize"[loc "ch";panLang.Const(n2w slots);panLang.Const(n2w slots);loc "out"].
Fixpoint emit_fields slots (ops:list hash_field):prog 64:=match ops with
|[]=>Seq(fixed_record_merge slots)release_return|op::xs=>Seq(emit_field op)(emit_fields slots xs) end.
Fixpoint quote_fields(p:prog 64):list hash_field:=match p with
|Seq(panLang.Call _ f args)q=>
if bool_decide(f=strlit "htr_u64_at") then match args with [src;dst]=>WordField src dst::quote_fields q|_=>[] end else
if bool_decide(f=strlit "htr_bytes_vector") then match args with [src;panLang.Const len;dst]=>VectorField src len dst::quote_fields q|_=>[] end else
if bool_decide(f=strlit "memcpy") then match args with [dst;src;_]=>CopyField src dst::quote_fields q|_=>[] end else []
|_=>[] end.
Definition fixed_record_program slots ops:=DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w slots);panLang.Const(n2w 32)]](emit_fields slots ops)).
Definition installed_fields(p:prog 64):=match p with DecCall _ _ _ _ (DecCall _ _ _ _ q)=>quote_fields q|_=>[] end.
Definition fixed_record_checked slots p:=let ops:=installed_fields p in
p=fixed_record_program slots ops /\forallb(field_fits(slots*32))ops=true /\
check_marks [] p=true /\writes_other_heap p=true /\excludes_site mem_init_mark after_memory_init p=true.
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
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz454 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz170 Qz414.
Import alignment.
Import Qz7ea Qz7eb.
Import Qz7ec Qz72f Qz2af Qz35d.
Import Qz7ef.
Import Qz7f3 Qz7f4 Qz7f2.
Import Qz7f5.
Definition reserve_hash_record key (size:exp 64)(tail:prog 64):=DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall key One(strlit "alloc")[size]tail).
Lemma reached_hash_buffer {F}(s t:state 64 F) key size tail hp out bytes ret:key<>strlit "out" ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->bytes<dimword 64 ->
(forall b:state 64 F,eval b size=Some(ValWord(n2w bytes))) ->
evaluate(reserve_hash_record key size tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached(reserve_hash_record key size tail)s tail b /\has_word b key hp /\has_word b(strlit "out")out /\
w2n hp+bytes<=dimword 64 /\memory b=memory s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros Ne M H Fit O Small Size E;set(p:=reserve_hash_record key size tail).
destruct(tail_binding_view _ _ _ _ _ p s s t ret (reached_root p s) E) as(vs & pc & ls & sh & val & z & f1 & Args & Look & _ & Mark & _ & At & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(Qz171.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2)(function_body guestFn_heap_mark) eq_refl (set_locals ls(dec_clock s)) z _ (proj1 M) Mark) as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x) in * end.
assert(C:code c=guest_table) by(exact(path_code p s (proj1 M) _ _ At)).
destruct(tail_binding_view _ _ _ _ _ p s c f1 ret At Body) as(args & pc2 & ls2 & sh2 & r & y & fin & A & L & _ & Call & _ & Here & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite(Size c) in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en y (n2w bytes) r C eq_refl Call) as(base & Ptr & Room & Limit & -> & Mem & _) end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base)) in Ptr;rewrite(f_equal snd Data:globals z=globals s) in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(heap_next hp(n2w bytes))) as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply bind_same|];split.
- unfold c,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);congruence || exact O.
- split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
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
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Lemma checked_fields_frame {F} root(start:state 64 F) a ch out slots:
mapped start ->slots<=2^58 ->w2n ch+slots*32<=dimword 64 ->w2n a+8<=w2n ch ->
w2n out+32<=dimword 64 ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->
(forall call s,reached root start call s ->fixed_field_mark call=true ->allocated_through(w2n a+8)(globals s)) ->
forall ops,forallb(field_fits(slots*32))ops=true ->forall s t ret,has_word s(strlit "ch")ch ->has_word s(strlit "out")out ->
reached root start(emit_fields slots ops)s ->evaluate(emit_fields slots ops,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Cap Room Old Fit Outside Floors ops;induction ops as[|op ops IH];intros Good s t ret Ch O Site E.
- destruct(returning_sequence (fixed_record_merge slots) _ _ _ _ eq_refl E) as(u & Merge & End).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl End) as(z & Rel & R).
assert(Here:reached root start(fixed_record_merge slots)s) by(eapply reached_child;[exact Site|apply seq_left_run]).
destruct(Floors _ s Here eq_refl) as(hp & H & Low & Hi);pose proof(path_code _ _ (proj1 M) _ _ Here) as C.
pose proof(merkle_call_frame s u (loc "ch")(panLang.Const(n2w slots))(panLang.Const(n2w slots))(loc "out") hp out slots C H Hi O eq_refl Cap Fit Merge) as W.
rewrite(return_zero_state _ _ _ R);change(memory z a=memory s a);rewrite(release_mark_memory u z (eq_trans(evaluate_code_invariant _ _ _ _ Merge)C) Rel);exact(W a Low Outside).
- apply Bool.andb_true_iff in Good as(Test & Next).
assert(Fall:Qzf0.falls_through(emit_field op)=true) by(destruct op;reflexivity).
destruct(returning_sequence (emit_field op) _ _ _ _ Fall E) as(u & Field & Tail).
assert(Here:reached root start(emit_field op)s) by(eapply reached_child;[exact Site|apply seq_left_run]).
destruct(Floors _ _ Here (field_observed op)) as(hp & H & Low & Hi).
pose proof(field_frame s u hp ch a (slots*32) op (path_mapped _ _ _ _ M Here) H Hi Low Ch Room Old Test Field) as W.
assert(L:locals u=locals s) by(destruct op;exact(proj1(discard_done _ _ _ _ Field))).
assert(At:reached root start(emit_fields slots ops)u) by(eapply reached_child;[exact Site|apply seq_right_run;exact Field]).
rewrite(IH Next u t ret ltac:(unfold has_word;rewrite L;exact Ch) ltac:(unfold has_word;rewrite L;exact O) At Tail);exact W.
Qed.
Definition record_hash_contract (p:prog 64):=forall F(s t:state 64 F) hp out ret,mapped s ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Theorem checked_record_sound slots p:slots<=2^58 ->fixed_record_checked slots p ->record_hash_contract p.
Proof.
intros Cap (Shape & Fields & Marks & Pure & NoInit) F s t hp out ret M H Fit O Room E;set(ops:=installed_fields p) in *.
assert(Size:forall b:state 64 F,eval b(Panop Mul[panLang.Const(n2w slots);panLang.Const(n2w 32)])=Some(ValWord(n2w(slots*32)))).
{ intro b;change(Some(ValWord((n2w slots:word 64)*n2w 32)%w)=Some(ValWord(n2w(slots*32))));rewrite word_mul_n2w;reflexivity. }
rewrite Shape in E;destruct(reached_hash_buffer s t (strlit "ch") _ (emit_fields slots ops) hp out (slots*32) ret ltac:(discriminate) M H Fit O
ltac:(change(2^58) with 288230376151711744 in Cap;change(dimword 64) with 18446744073709551616;lia) Size E) as(b & fin & Site & Ch & Ob & CellsFit & Mem & Tail & End).
change(reached(fixed_record_program slots ops)s(emit_fields slots ops)b) in Site;rewrite <-Shape in Site.
intros a Old Outside;assert(Floor:allocated_through(w2n a+8)(globals s)) by(exists hp;split;[exact H|lia]).
assert(All:forall call st,reached p s call st ->fixed_field_mark call=true ->allocated_through(w2n a+8)(globals st)).
{ intros call st Path Mark;refine(runtime_heap_floor p s _ (proj1 M) _ fixed_field_mark field_writers_excluded Marks Pure Floor call st Path Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) p s q y (proj1 M) NoInit Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q. }
rewrite End,(checked_fields_frame p s a hp out slots M Cap CellsFit Old Room Outside All ops Fields b fin ret Ch Ob Site Tail),Mem;reflexivity.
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
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Theorem withdrawal_hash_frame:record_hash_contract(function_body guestFn_htr_withdrawal).
Proof. apply(checked_record_sound 4);[change(4<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem deposit_hash_frame:record_hash_contract(function_body guestFn_htr_deposit).
Proof. apply(checked_record_sound 5);[change(5<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem wdreq_hash_frame:record_hash_contract(function_body guestFn_htr_wdreq).
Proof. apply(checked_record_sound 3);[change(3<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem cons_hash_frame:record_hash_contract(function_body guestFn_htr_cons).
Proof. apply(checked_record_sound 3);[change(3<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem bdep_hash_frame:record_hash_contract(function_body guestFn_htr_bdep).
Proof. apply(checked_record_sound 4);[change(4<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
Theorem bexit_hash_frame:record_hash_contract(function_body guestFn_htr_bexit).
Proof. apply(checked_record_sound 2);[change(2<=288230376151711744);lia|vm_compute;repeat split;reflexivity]. Qed.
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
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Lemma checked_record_call {F}(s t:state 64 F) f key body src dst hp out:
FLOOKUP guest_table(strlit f)=Some([(key,One);(strlit "out",One)],(body,One)) ->
record_hash_contract body ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard f[src;dst],s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros Fn Frame M H Fit D Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite D in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Frame F en z hp out rv M H Fit _ Room Run) end.
unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma installed_record_call {F}(s t:state 64 F) f src dst hp out:
List.In f ["htr_withdrawal";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"] ->
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->
evaluate(discard f[src;dst],s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- apply(checked_record_call s t _ (strlit "w") (function_body guestFn_htr_withdrawal) src dst hp out);[vm_compute;reflexivity|exact withdrawal_hash_frame].
- apply(checked_record_call s t _ (strlit "e") (function_body guestFn_htr_deposit) src dst hp out);[vm_compute;reflexivity|exact deposit_hash_frame].
- apply(checked_record_call s t _ (strlit "e") (function_body guestFn_htr_wdreq) src dst hp out);[vm_compute;reflexivity|exact wdreq_hash_frame].
- apply(checked_record_call s t _ (strlit "e") (function_body guestFn_htr_cons) src dst hp out);[vm_compute;reflexivity|exact cons_hash_frame].
- apply(checked_record_call s t _ (strlit "e") (function_body guestFn_htr_bdep) src dst hp out);[vm_compute;reflexivity|exact bdep_hash_frame].
- apply(checked_record_call s t _ (strlit "e") (function_body guestFn_htr_bexit) src dst hp out);[vm_compute;reflexivity|exact bexit_hash_frame].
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
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Definition request_source:exp 64:=Op Add[loc "p";Panop Mul[loc "i";loc "sz"]].
Definition request_destination:=indexed_address(strlit "roots")(strlit "i")32.
Definition request_choice (c:N*string):prog 64:=If(Cmp Equal(loc "kind")(panLang.Const(n2w(fst c))))
(discard(snd c)[request_source;request_destination])panLang.Skip.
Definition request_choices:list (N*string):=[(0,"htr_deposit");(1,"htr_wdreq");(2,"htr_cons");(3,"htr_bdep");(4,"htr_bexit")].
Definition request_increment:prog 64:=Assign Local(strlit "i")(Op Add[loc "i";panLang.Const(n2w 1)]).
Fixpoint request_dispatch cs:=match cs with []=>request_increment|c::rest=>Seq(request_choice c)(request_dispatch rest) end.
Definition request_guard:exp 64:=Cmp Less(loc "i")(loc "n").
Definition request_hash_loop:=While request_guard(request_dispatch request_choices).


Definition request_choice_site(p:prog 64):=existsb(fun c=>bool_decide(p=request_choice c))request_choices.
Lemma request_choice_observed c:In c request_choices ->request_choice_site(request_choice c)=true.
Proof. intro H;apply existsb_exists;exists c;split;[exact H|apply bool_decide_spec;reflexivity]. Qed.
Lemma request_choice_frame {F}(s t:state 64 F) c roots i n hp a:
In c request_choices ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n a+8<=w2n hp ->
has_word s(strlit "roots")roots ->has_word s(strlit "i")i ->w2n i<n ->w2n roots+32*n<=dimword 64 ->
w2n a+8<=w2n roots ->evaluate(request_choice c,s)=(None,t) ->locals t=locals s /\memory t a=memory s a.
Proof.
intros Member M H Hi Old R I Less Room Below E;destruct(if_normal_side _ _ _ _ _ E) as[Call|Skip].
- assert(Name:List.In(snd c)["htr_withdrawal";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"]).
{ destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto. }
assert(Addr:w2n(indexed_word roots i 32)=w2n roots+32*w2n i).
{ unfold indexed_word,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 32:word 64)) with 32;rewrite (N.mod_small(w2n i*32)) by lia;rewrite N.mod_small by lia;lia. }
split;[exact(proj1(discard_done _ _ _ _ Call))|].
apply(installed_record_call s t (snd c) request_source request_destination hp (indexed_word roots i 32) Name M H Hi
(indexed_eval _ _ _ _ _ _ R I) ltac:(rewrite Addr;lia) Call a Old);left;rewrite Addr;lia.
- rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;injection Skip as <-;auto.
Qed.
Lemma request_dispatch_frame {F} root(start:state 64 F) a roots i n:
mapped start ->w2n i<n ->w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->
(forall p s,reached root start p s ->request_choice_site p=true ->allocated_through(w2n a+8)(globals s)) ->
forall cs, incl cs request_choices ->forall s t, reached root start(request_dispatch cs)s ->
has_word s(strlit "roots")roots ->has_word s(strlit "i")i ->evaluate(request_dispatch cs,s)=(None,t) ->
exists u,reached root start request_increment u /\locals u=locals s /\memory u a=memory s a /\evaluate(request_increment,u)=(None,t).
Proof.
intros M Less Room Below Floors cs;induction cs as[|c rest IH];intros Sub s t Site R I E.
- exists s;auto.
- destruct(seq_done _ _ _ _ E) as(u & Choice & Tail).
assert(At:reached root start(request_choice c)s) by(eapply reached_child;[exact Site|apply seq_left_run]).
assert(Member:In c request_choices) by(apply Sub;left;reflexivity).
destruct(Floors _ _ At(request_choice_observed _ Member)) as(hp & H & Old & Hi).
destruct(request_choice_frame s u c roots i n hp a Member (path_mapped _ _ _ _ M At) H Hi Old R I Less Room Below Choice) as(L & W).
destruct(IH ltac:(intros x X;apply Sub;right;exact X) u t ltac:(eapply reached_child;[exact Site|apply seq_right_run;exact Choice])
ltac:(unfold has_word;rewrite L;exact R) ltac:(unfold has_word;rewrite L;exact I) Tail) as(v & Last & Ls & Cell & Run).
exists v;split;[exact Last|rewrite Ls,L,Cell,W;auto].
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
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Lemma request_guard_bound {F}(s:state 64 F) j n w:j<=n ->n<=2^32 ->
has_word s(strlit "i")(n2w j) ->has_word s(strlit "n")(n2w n) ->eval s request_guard=Some(ValWord w) ->w<>n2w 0 ->j<n.
Proof.
intros Le Cap I N;cbn [request_guard loc eval];rewrite I,N;cbn [asm.word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec (Zs(n2w j:word 64))(Zs(n2w n:word 64)));intros [= <-] NZ;[|contradiction].
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold signed_index in *;
change(INT_MIN 64) with 9223372036854775808 in *;change(2^32) with 4294967296 in Cap;
rewrite !w2n_n2w in *;change(dimword 64) with 18446744073709551616 in *;
repeat rewrite N.mod_small in * by lia;lia.
Qed.
Theorem request_hash_loop_frame {F} root(start s t:state 64 F) roots n a:
mapped start ->reached root start request_hash_loop s ->n<=2^32 ->
has_word s(strlit "roots")roots ->has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")(n2w n) ->
w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->
(forall p st,reached root start p st ->request_choice_site p=true ->allocated_through(w2n a+8)(globals st)) ->
evaluate(request_hash_loop,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Map Site Bound R I Nw Room Old Floor Run.
assert(A:forall fuel st j,clock st=fuel ->j<=n ->reached root start request_hash_loop st ->
has_word st(strlit "roots")roots ->has_word st(strlit "i")(n2w j) ->has_word st(strlit "n")(n2w n) ->
evaluate(request_hash_loop,st)=(None,t) ->memory t a=memory st a).
{ induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0);intros st j <- Le At Rs Is Ns E.
unfold request_hash_loop in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st request_guard) as[[[w]| | ]|] eqn:G;try discriminate E;destruct(negb _) eqn:On;[|injection E as <-;reflexivity].
assert(Nz:w<>n2w 0) by(intro Eq;subst;discriminate On).
destruct(clock st=?0) eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
set(body:=request_dispatch request_choices) in *;destruct(evaluate(body,dec_clock st)) as[[r|]z] eqn:Step in E.
- pose proof(byte_flow_sound body eq_refl _ _ _ Step) as Q;destruct r;try discriminate;contradiction.
- pose proof(request_guard_bound st j n w Le Bound Is Ns G Nz) as Less.
assert(Here:reached root start body(dec_clock st)) by(eapply reached_child;[exact At|apply(while_body_run request_guard body st w G Nz Time)]).
assert(Bits:w2n(n2w j:word 64)=j) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Bound;lia]).
destruct(request_dispatch_frame root start a roots (n2w j) n Map ltac:(rewrite Bits;exact Less) Room Old Floor request_choices
(fun _ P=>P) (dec_clock st) z Here Rs Is Step) as(u & _ & _ & Cell & Bump).
destruct(assignment_state _ _ _ _ Bump) as(x & V & Z);assert(W:memory z a=memory st a) by(rewrite Z;exact Cell).
assert(Back:reached root start request_hash_loop z) by(eapply reached_child;[exact At|apply(while_next_run request_guard body st w None z G Nz Time Step (or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step) as Spent;change(clock z<=clock st-1) in Spent.
pose proof(nested_stride_sound(strlit "roots")body 0 eq_refl (dec_clock st) roots Rs) as R2;
pose proof(nested_stride_sound(strlit "n")body 0 eq_refl (dec_clock st) (n2w n) Ns) as N2;
pose proof(nested_stride_sound(strlit "i")body 1 eq_refl (dec_clock st) (n2w j) Is) as I2;
rewrite Step,(proj1 WORD_ADD_0) in R2,N2;rewrite Step,word_add_n2w in I2.
exact(eq_trans(IH(clock z) ltac:(lia) z (j+1) eq_refl ltac:(lia) Back R2 I2 N2 E)W). }
exact(A(clock s)s 0 eq_refl ltac:(lia) Site R I Nw Run).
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
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80c.
Definition guarded_record_site(p:prog 64):=match p with
|If _ (panLang.Call _ f _) _=>existsb(fun c=>bool_decide(f=strlit(snd c)))request_choices
|_=>false end.
Lemma guarded_record_observed p:request_choice_site p=true ->guarded_record_site p=true.
Proof. intros Check;apply existsb_exists in Check as(c & Member & Eq);apply bool_decide_spec in Eq;subst p;
destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity. Qed.
Example request_choice_writers:forallb(excluded_entry guarded_record_site Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem installed_request_loop_preserves {F}(s t:state 64 F) roots n a:
mapped s ->allocated_through(w2n a+8)(globals s) ->n<=2^32 ->
has_word s(strlit "roots")roots ->has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")(n2w n) ->
w2n roots+32*n<=dimword 64 ->w2n a+8<=w2n roots ->
evaluate(request_hash_loop,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Floor Cap R I Nw Room Old E;refine(request_hash_loop_frame request_hash_loop s s t roots n a M (reached_root _ _) Cap R I Nw Room Old _ E).
intros p st Path Mark;refine(runtime_heap_floor request_hash_loop s _ (proj1 M) _ guarded_record_site request_choice_writers
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) Floor p st Path (guarded_record_observed p Mark)).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) request_hash_loop s q y (proj1 M)
ltac:(vm_compute;reflexivity) Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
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
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz807.
Definition request_buffer_size:exp 64:=Op Add[Panop Mul[loc "n";panLang.Const(n2w 32)];panLang.Const(n2w 32)].
Lemma request_buffer_size_eval {F}(s:state 64 F) n:
has_word s(strlit "n")(n2w n) ->eval s request_buffer_size=Some(ValWord(n2w(n*32+32))).
Proof. intro N;cbn [request_buffer_size eval loc extra.OPT_MMAP];rewrite N.
change(Some(ValWord(((n2w n*n2w 32)+(n2w 32+n2w 0))%w:word 64))=Some(ValWord(n2w(n*32+32)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. Qed.
Lemma reached_request_buffer {F}(s t:state 64 F) tail hp out n ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->
evaluate(reserve_hash_record(strlit "roots") request_buffer_size tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached(reserve_hash_record(strlit "roots")request_buffer_size tail)s tail b /\
has_word b(strlit "roots")hp /\has_word b(strlit "out")out /\has_word b(strlit "n")(n2w n) /\
w2n hp+(n*32+32)<=dimword 64 /\memory b=memory s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit O Nw Cap E;set(p:=reserve_hash_record(strlit "roots")request_buffer_size tail).
assert(Small:n*32+32<dimword 64) by(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Cap;lia).
destruct(tail_binding_view _ _ _ _ _ p s s t ret (reached_root p s) E) as(vs & pc & ls & sh & val & z & f1 & Args & Look & _ & Mark & _ & At & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(Qz171.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2)(function_body guestFn_heap_mark) eq_refl (set_locals ls(dec_clock s)) z _ (proj1 M) Mark) as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x) in * end.
assert(C:code c=guest_table) by(exact(path_code p s (proj1 M) _ _ At)).
destruct(tail_binding_view _ _ _ _ _ p s c f1 ret At Body) as(args & pc2 & ls2 & sh2 & r & y & fin & A & L & _ & Call & _ & Here & Tail & ->).
assert(Nc:has_word c(strlit "n")(n2w n)) by(unfold c,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
cbn [extra.OPT_MMAP] in A;rewrite(request_buffer_size_eval c n Nc) in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en y (n2w(n*32+32)) r C eq_refl Call) as(base & Ptr & Room & Limit & -> & Mem & _) end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base)) in Ptr;rewrite(f_equal snd Data:globals z=globals s) in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(heap_next hp(n2w(n*32+32)))) as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply bind_same|];split.
- unfold c,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O.
- split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nc|];split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End Qz80e.

Module Qz80f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7f9 Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7f5 Qz7ee Qz7e9.
Lemma progressive_call_frame {F}(s t:state 64 F) data count dest hp out n:mapped s ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->
n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(discard "merkleize_progressive"[data;count;dest],s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Nw Bound Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s data);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "merkleize_progressive")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_merkleize_progressive,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(progressive_output_frame en z hp out n rv M H Fit _ _ Bound Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition build_list_digest:=discard "merkleize_progressive"[loc "roots";loc "n";loc "out"].
Definition mix_list_length:=discard "mix_in_length"[loc "out";loc "len";loc "out"].
Definition prior_hash_cell {F}(s t:state 64 F) (hp scratch out:word 64):=forall a,
w2n a+8<=w2n hp ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Theorem chunk_list_hash_frame {F}(s t:state 64 F) hp scratch out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_plist_chunks,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit Sc ScratchFit O Nw Bound Room E.
destruct(returning_sequence build_list_digest _ _ _ _ eq_refl E) as(u & Build & Tail).
destruct(returning_sequence mix_list_length _ _ _ _ eq_refl Tail) as(v & Mix & R).
pose proof(progressive_call_frame s u (loc "roots")(loc "n")(loc "out") hp out n M H Fit O Nw Bound Room Build) as W.
pose proof(proj1(discard_done _ _ _ _ Build)) as Lu.
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite Lu;exact O).
assert(Su:FLOOKUP(globals u)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ destruct length_path_checks as(_ & Entries & _);rewrite(run_keeps_key _ _ Entries (build_list_digest,s)(proj1 M) eq_refl _ _ Build);exact Sc. }
destruct(ordinary_call_exit _ _ _ _ _ Mix Logic.I) as(args & pc & ls & sh & rv & last & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval u)[loc "out";loc "len";loc "out"]=Some args) in Args;cbn [extra.OPT_MMAP] in Args.
change(eval u(loc "out")=Some(ValWord out)) in Ou;rewrite Ou in Args;destruct(eval u(loc "len"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "mix_in_length")=Some([(strlit "root",One);(strlit "len",One);(strlit "out",One)],(function_body guestFn_mix_in_length,One))) by(vm_compute;reflexivity).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Build)(proj1 M)) as Cu;unfold lookup_code in L;rewrite Cu,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>pose proof(mix_length_frame en last scratch out rv Cu Su ltac:(unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity) ScratchFit Room Run) as Wm end.
intros a Old S D;rewrite(return_zero_state _ _ _ R);change(memory last a=memory s a);exact(eq_trans(Wm a S D)(W a Old D)).
Qed.
End Qz80f.

Module Qz810.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7f9 Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7f5 Qz7ee Qz7e9.
Import Qz80f Qz803 Qz802 Qz7fe Qz804.
Lemma chunk_list_call_frame {F}(s t:state 64 F) data count len dest hp scratch out n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(discard "htr_plist_chunks"[data;count;len;dest],s)=(None,t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit Sc O Nw Cap Safe Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s data),(eval s len);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_plist_chunks")=Some([(strlit "roots",One);(strlit "n",One);(strlit "len",One);(strlit "out",One)],(function_body guestFn_htr_plist_chunks,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(chunk_list_hash_frame en z hp scratch out n rv M H Fit Sc Safe _ _ Cap Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition progressive_packed_call:=discard "htr_plist_chunks"[packed_part 0;packed_part 1;loc "n";loc "out"].
Theorem progressive_bytes_frame {F}(s t:state 64 F) hp scratch out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_pbytes,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E.
destruct(marked_pack_prefix s t (Seq progressive_packed_call release_return) hp out n ret M H Fit Nw O Cap E)
as(b & fin & next & Mb & Range & Hn & Count & Ob & _ & Sb & Tmp & Body & End).
destruct(returning_sequence progressive_packed_call _ _ _ _ eq_refl Body) as(u & ListRun & Rest).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Rest) as(z & Rel & R).
pose proof(chunk_list_call_frame b u (packed_part 0)(packed_part 1)(loc "n")(loc "out") next scratch out ((n+31)/32) Mb Hn (proj2 Range)
(eq_trans Sb Sc) Ob Count ltac:(change(2^32) with 4294967296 in Cap|-*;lia) Safe Room ListRun) as W.
intros a Old S D;rewrite End,(return_zero_state _ _ _ R);change(memory z a=memory s a);rewrite(release_mark_memory u z (eq_trans(evaluate_code_invariant _ _ _ _ ListRun)(proj1 Mb)) Rel).
rewrite(W a ltac:(lia) S D);apply Tmp;left;exact Old.
Qed.
End Qz810.

Module Qz811.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Definition request_list_hash:=function_body guestFn_htr_request_list.
Definition hash_request_roots:=discard "htr_plist_chunks"[loc "roots";loc "n";loc "n";loc "out"].
Definition request_loop_tail:=Seq request_hash_loop(Seq hash_request_roots release_return).
Definition request_list_sites(p:prog 64):=match p with While _ (Seq h _)=>guarded_record_site h
|_=>invokes_name(strlit "htr_plist_chunks")p end.
Example request_list_writers:forallb(excluded_entry request_list_sites Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem request_list_frame {F}(s t:state 64 F) hp scratch out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(request_list_hash,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E.
destruct(reached_request_buffer s t (Dec(strlit "i")One(panLang.Const(n2w 0))request_loop_tail) hp out n ret M H Fit O Nw Cap E)
as(b & fin & Site & Roots & Ob & Nb & Space & Before & Decl & End).
change(reached request_list_hash s (Dec(strlit "i")One(panLang.Const(n2w 0))request_loop_tail) b) in Site.
destruct(declared_return_view _ _ _ _ request_list_hash s b fin ret Site Decl) as(v & f & Zero & Inside & Body & End2).
injection Zero as <-;lazymatch type of Body with evaluate(_,?st)=_=>set(c:=st) in * end.
destruct(Qz8f.seq_return_after request_hash_loop _ _ _ _ (fun x z v X=>byte_flow_sound request_hash_loop eq_refl x z _ X) Body) as(u & Loop & Tail).
destruct(returning_sequence hash_request_roots _ _ _ _ eq_refl Tail) as(y & Hash & Close).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Close) as(z & Release & Done).
assert(At:reached request_list_hash s request_hash_loop c) by(eapply reached_child;[exact Inside|apply seq_left_run]).
assert(Final:reached request_list_hash s hash_request_roots u) by(eapply reached_child;[eapply reached_child;[exact Inside|apply seq_right_run;exact Loop]|apply seq_left_run]).
assert(Rc:has_word c(strlit "roots")hp) by(unfold c,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Roots).
assert(Nc:has_word c(strlit "n")(n2w n)) by(unfold c,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nb).
assert(Oc:has_word c(strlit "out")out) by(unfold c,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ob).
pose proof(nested_stride_sound(strlit "out")request_hash_loop 0 eq_refl c out Oc) as Ou;
pose proof(nested_stride_sound(strlit "n")request_hash_loop 0 eq_refl c (n2w n) Nc) as Nu;rewrite Loop,(proj1 WORD_ADD_0) in Ou,Nu.
destruct length_path_checks as(_ & K & _);pose proof(proj2(reached_keeps_key _ _ K request_list_hash s _ _ (proj1 M) eq_refl Final)) as Key.
intros a Old Sep D;assert(Floor:allocated_through(w2n a+8)(globals s)) by(exists hp;split;[exact H|lia]).
assert(Floors:forall p st,reached request_list_hash s p st ->request_list_sites p=true ->allocated_through(w2n a+8)(globals st)).
{ intros p st Path Mark;refine(runtime_heap_floor request_list_hash s _ (proj1 M) _ request_list_sites request_list_writers eq_refl eq_refl Floor p st Path Mark).
intros q y0 args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) request_list_hash s q y0 (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q. }
pose proof(installed_request_loop_preserves c u hp n a (path_mapped _ _ _ _ M At)(Floors _ _ At eq_refl) Cap Rc (bind_same _ _ _) Nc ltac:(lia) Old Loop) as W.
destruct(Floors _ _ Final eq_refl) as(next & Hn & Low & Hi).
pose proof(chunk_list_call_frame u y (loc "roots")(loc "n")(loc "n")(loc "out") next scratch out n (path_mapped _ _ _ _ M Final) Hn Hi (eq_trans Key Sc) Ou Nu Cap Safe Room Hash a Low Sep D) as V.
rewrite End,End2,(return_zero_state _ _ _ Done);change(memory z a=memory s a);
rewrite(release_mark_memory y z (eq_trans(evaluate_code_invariant _ _ _ _ Hash)(path_code _ _ (proj1 M) _ _ Final)) Release),V,W;change(memory b a=memory s a);rewrite Before;reflexivity.
Qed.
End Qz811.

Module Qz812.
Import Base.
Import words.
Import lemmas.
Import Qz115.
Open Scope N_scope.

Import Qz30b.
Section FixedWidth.
Variable d:N.
Hypothesis positive:0<d.
Definition prefix_division a i q r :=
exists hi,q=hi*2^i /\ a/2^i=d*hi+r /\ r<d.
Lemma division_initial a : a<2^64 ->prefix_division a 64 0 0.
Proof. intro Fit;exists 0;rewrite N.div_small by exact Fit;repeat split;try ring;exact positive. Qed.
Lemma division_bit a j q r : prefix_division a (N.succ j) q r ->
let v:=next_remainder a j r in
if v <? d then prefix_division a j q v
else prefix_division a j (N.lor q (2^j)) (v-d).
Proof.
intros (hi & -> & Prefix & Small) v.
pose proof(prefix_halving a j) as Split;rewrite Prefix in Split.
assert(Next:a/2^j=d*(2*hi)+v) by (unfold v,next_remainder;nia).
pose proof(N.mod_lt (a/2^j) 2 ltac:(discriminate)) as Bit.
rewrite N.pow_succ_r' by lia.
destruct(N.ltb_spec v d) as [Low|High].
- exists(2*hi);repeat split;auto;ring.
- assert(Or:N.lor (hi*(2*2^j)) (2^j)=(2*hi+1)*2^j).
{ replace (hi*(2*2^j)) with ((2*hi)*2^j) by ring.
replace (2^j) with (1*2^j) at 2 by ring.
rewrite <-!N.shiftl_mul_pow2,<-N.shiftl_lor,N.shiftl_mul_pow2.
rewrite N.shiftl_mul_pow2.
change (N.lor (2*hi) 1*2^j=(2*hi+1)*2^j).
replace (2*hi) with (hi*2) by ring;change (N.lor (hi*2^1) 1*2^j=(hi*2+1)*2^j).
rewrite N.lor_comm,pack_lanes by reflexivity;change (2^1) with 2;ring. }
exists (2*hi+1);repeat split;try assumption;unfold v,next_remainder in *;nia.
Qed.
Lemma division_answer a q r:prefix_division a 0 q r ->q=a/d /\r=a mod d.
Proof.
intros (hi & Q & A & R);change(2^0) with 1 in *;rewrite N.mul_1_r in Q;rewrite N.div_1_r in A.
subst q;split;[eapply N.div_unique|eapply N.mod_unique];eauto.
Qed.
End FixedWidth.
End Qz812.

Module Qz813.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qz30a Qz30b Qz3 Qz1 Qz13 Qzd6 Qz64 Qz5 Qz115 Qz2ab.
Open Scope N_scope.

Import Qz30c Qz1c Qz40.
Local Opaque evaluate.
Import Qz812.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=192.
Definition division_state {F} (s:state 64 F) a (i:N):=exists iw q r,
has_word s (strlit "a") a /\has_word s (strlit "b") (n2w d) /\
has_word s (strlit "i") iw /\has_word s (strlit "q") q /\has_word s (strlit "r") r /\
w2n iw=i /\ prefix_division d (w2n a) i (w2n q) (w2n r).
Local Ltac slots:=unfold has_word in *;cbn [set_var set_locals locals] in *;repeat rewrite FLOOKUP_UPDATE;auto.
Lemma division_iteration {F} (s t:state 64 F) a j :
j<64 -> division_state s a (N.succ j) ->evaluate(division_step,s)=(None,t) ->division_state t a j.
Proof.
intros Bits (iw & q & r & A & B & I & Q & R & Index & Inv) Run.
destruct(seq_done _ _ _ _ Run) as (u & Dec & Tail).
destruct(assignment_state _ _ _ _ Dec) as (iv & V & ->).
cbn [eval extra.OPT_MMAP] in V;rewrite I in V;injection V as <-.
set (jw:=(iw-n2w 1)%w);set (u:=set_var(strlit "i")(ValWord jw)s) in *.
assert(J:w2n jw=j) by (unfold jw;rewrite word_sub_w2n;[change(w2n(n2w 1:word 64)) with 1;lia|apply WORD_LS;change(1<=w2n iw);lia]).
destruct(seq_done _ _ _ _ Tail) as (z & Shift & Branch).
destruct(assignment_state _ _ _ _ Shift) as (rv & V & ->).
assert(Low:w2n r<d) by (destruct Inv as (? & _ & _ & L);exact L).
change(eval u shift_remainder=Some rv) in V.
rewrite (shift_input u a jw r ltac:(unfold u;slots) ltac:(unfold u;slots) ltac:(unfold u;slots) ltac:(lia) ltac:(lia)),J in V.
injection V as <-;set (v:=next_remainder(w2n a) j (w2n r)) in *.
set (z:=set_var(strlit "r")(ValWord(n2w v))u) in *.
assert(Fit:v<dimword 64) by (unfold v,next_remainder;pose proof(N.mod_lt (w2n a/2^j) 2 ltac:(discriminate));change(dimword 64) with 18446744073709551616;lia).
assert(Zr:has_word z (strlit "r")(n2w v)) by (unfold z;slots).
assert(Zb:has_word z (strlit "b")(n2w d)) by (unfold z,u;slots).
pose proof(division_bit d (proj1 width) _ _ _ _ Inv) as Step;cbv zeta in Step;fold v in Step.
change(evaluate(reduce_remainder,z)=(None,t)) in Branch.
rewrite evaluate_eqn in Branch;cbn [reduce_remainder evaluate_body eval Qz2ab.local_arg] in Branch;rewrite Zr,Zb in Branch.
cbn [ValWord word_cmp] in Branch.
rewrite word_lo_w2n in Branch;assert(Dw:w2n(n2w d:word 64)=d) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]);rewrite Dw in Branch.
rewrite w2n_n2w,N.mod_small in Branch by exact Fit.
destruct (v<?d) eqn:Less;try rewrite Less in Step.
- change(evaluate(panLang.Skip,z)=(None,t)) in Branch;rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;injection Branch as <-.
exists jw,q,(n2w v);repeat split;try (unfold z,u;slots);try exact J.
rewrite w2n_n2w,N.mod_small by exact Fit;exact Step.
- destruct(seq_done _ _ _ _ Branch) as (y & Sub & Write).
destruct(assignment_state _ _ _ _ Sub) as (rv & V & ->).
cbn [eval Qz2ab.local_arg extra.OPT_MMAP] in V;rewrite Zr,Zb in V;injection V as <-.
set (rw:=(n2w v-n2w d)%w:word 64);set (y:=set_var(strlit "r")(ValWord rw)z) in *.
destruct(assignment_state _ _ _ _ Write) as (val & V & ->).
change(eval y q_update=Some val) in V.
rewrite(set_quotient_bit y q jw ltac:(unfold y,z,u;slots) ltac:(unfold y,z,u;slots) ltac:(lia)),J in V;injection V as <-.
exists jw,(n2w(N.lor(w2n q)(2^j))),rw;repeat split;try (unfold y,z,u;slots);try exact J.
assert(High:d<=v) by (apply N.ltb_ge;exact Less).
assert(Rw:w2n rw=v-d).
{ unfold rw;rewrite word_sub_w2n;[rewrite Dw,w2n_n2w,N.mod_small by exact Fit;reflexivity|apply WORD_LS;rewrite Dw;rewrite w2n_n2w,N.mod_small by exact Fit;exact High]. }
rewrite Rw,w2n_n2w,N.mod_small;[exact Step|].
change(N.lor(w2n q)(2^j)<2^64);apply or_fits;[lia|exact(w2n_lt q)|apply N.pow_lt_mono_r;lia].
Qed.

End FixedWidth.
End Qz813.

Module Qz814.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.


Import Ast.
Import Qz30a Qz30b Qz3 Qz1 Qz13 Qzd6 Qz64 Qz5 Qz115 Qz2ab.
Open Scope N_scope.

Import Qz30c Qz1c Qz40.
Import Qz30d Qzdf Qz4d.
Local Opaque evaluate.
Import Qz30e Qz812 Qz813.
Section FixedWidth.
Variable d:N.
Hypothesis width:0<d<=192.
Lemma division_loop_exit {F} (s t:state 64 F) a i:
i<=64 ->division_state d s a i ->evaluate(division_loop,s)=(None,t) ->division_state d t a 0.
Proof.
revert s;induction i using (well_founded_induction N.lt_wf_0).
intros s Small Inv E.
destruct Inv as (iw & q & r & A & B & I & Q & R & Index & D).
rewrite evaluate_eqn in E;cbn [division_loop evaluate_body] in E;rewrite fix_clock_evaluate in E.
cbn [countdown_guard eval] in E;rewrite I in E;cbn [ValWord word_cmp] in E;rewrite word_lt_Zs in E.
assert(Signed:Zs iw=Z.of_N i).
{ unfold Zs;change(INT_MIN 64) with 9223372036854775808;rewrite Index;destruct(N.leb_spec 9223372036854775808 i);[lia|reflexivity]. }
rewrite Signed in E;change(Zs(n2w 0:word 64)) with 0%Z in E.
destruct(Z.ltb_spec 0 (Z.of_N i)) as [Pos|Zero].
- destruct(clock s=?0);[discriminate|].
destruct(evaluate(division_step,dec_clock s)) as [res u] eqn:Body.
destruct(assignment_outcomes division_step eq_refl _ _ _ Body) as [Ok|Bad];subst res;[|discriminate].
assert(Succ:i=N.succ(i-1)) by lia.
apply(H (i-1) ltac:(lia) u ltac:(lia));[|exact E].
apply(division_iteration d width (dec_clock s) u a (i-1) ltac:(lia));[|exact Body].
rewrite <-Succ;exists iw,q,r;repeat split;assumption.
- assert(Z:i=0) by lia;rewrite Z in D,Index;injection E as <-;exists iw,q,r;repeat split;assumption || reflexivity.
Qed.
Definition quotient_result (a:word 64):=panSem.RStruct[ValWord(n2w(w2n a/d):word 64);ValWord(n2w(w2n a mod d):word 64)].
Local Ltac slots:=unfold has_word in *;cbn [set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;auto.
Lemma initialized_answer {F} (s t:state 64 F) a val:
has_word s (strlit "a") a ->has_word s (strlit "b")(n2w d) ->
evaluate(initialize_division,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;destruct(returned_decl _ _ _ _ _ _ _ E) as (q0 & t1 & Init & B1 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B1) as (r0 & t2 & Init & B2 & _);injection Init as <-.
destruct(returned_decl _ _ _ _ _ _ _ B2) as (i0 & t3 & Init & B3 & _);injection Init as <-.
set (entry:=set_var(strlit "i")(ValWord(n2w 64))(set_var(strlit "r")(ValWord(n2w 0))(set_var(strlit "q")(ValWord(n2w 0))s))).
change(evaluate(Seq division_loop qr_result,entry)=(Some(panSem.Return val),t3)) in B3.
rewrite evaluate_eqn in B3;cbn [evaluate_body] in B3;rewrite fix_clock_evaluate in B3.
destruct(evaluate(division_loop,entry)) as [[res|] u] eqn:L.
{ injection B3 as -> ->;exfalso;exact(all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros e X;discriminate X) division_loop eq_refl _ _ _ L). }
assert(Init:division_state d entry a 64).
{ exists(n2w 64),(n2w 0),(n2w 0);repeat split;try (unfold entry;slots);apply division_initial;[lia|exact(w2n_lt a)]. }
destruct(division_loop_exit entry u a 64 ltac:(lia) Init L) as (iw & q & r & _ & _ & _ & Q & R & _ & D).
destruct(division_answer d _ _ _ D) as (Qu & Re).
rewrite evaluate_eqn in B3;cbn [qr_result evaluate_body eval local_arg extra.OPT_MMAP] in B3;rewrite Q,R in B3.
cbn [option.OPTION_BIND option_map] in B3;destruct(_<=?_) in B3;[injection B3 as <- _|discriminate].
unfold quotient_result;rewrite <-Qu,<-Re,!n2w_w2n;reflexivity.
Qed.

Theorem guest_divide_fixed_width {F} (s t:state 64 F) a val:
has_word s (strlit "a") a ->has_word s (strlit "b")(n2w d) ->
evaluate(function_body guestFn_udivmod,s)=(Some(panSem.Return val),t) ->val=quotient_result a.
Proof.
intros A B E;rewrite division_shape,evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Dw:w2n(n2w d:word 64)=d) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
assert(Ne:(n2w d:word 64)<>n2w 0) by(intro Eq;rewrite Eq in Dw;change(0=d) in Dw;lia).
assert(Guard:evaluate(zero_divisor_guard,s)=(None,s)).
{ rewrite evaluate_eqn;cbn [zero_divisor_guard function_body guestFn_udivmod body evaluate_body eval];rewrite B.
cbn [ValWord word_cmp];destruct(bool_decide ((n2w d:word 64)=n2w 0)) eqn:D;[apply bool_decide_spec in D;contradiction|].
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Cond:eval s (Cmp Lower (local_arg "a") (local_arg "b"))=
Some(ValWord(if w2n a<?d then n2w 1 else n2w 0))).
{ cbn [local_arg eval];rewrite A,B;cbn [ValWord word_cmp];rewrite word_lo_w2n,Dw;reflexivity. }
rewrite (evaluate_eqn short_dividend_guard s) in E.
change short_dividend_guard with (If (Cmp Lower (local_arg "a")(local_arg "b"))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"])) panLang.Skip) in E.
cbn [evaluate_body] in E;rewrite Cond in E;destruct(N.ltb_spec (w2n a) d) as [Small|Large].
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);local_arg "a"]),s) with
|(None,u)=>evaluate(initialize_division,u)|(Some _ as res,u)=>(res,u) end=(Some(panSem.Return val),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body eval local_arg extra.OPT_MMAP] in E;rewrite A in E.
cbn [option.OPTION_BIND option_map] in E;destruct(_<=?_) in E;[injection E as <- _|discriminate].
unfold quotient_result;rewrite N.div_small,N.mod_small by exact Small;rewrite n2w_w2n;reflexivity.
- change(match evaluate(panLang.Skip,s) with
|(None,u)=>evaluate(initialize_division,u)|(Some _ as res,u)=>(res,u) end=(Some(panSem.Return val),t)) in E.
rewrite (evaluate_eqn panLang.Skip s) in E;exact(initialized_answer s t a val A B E).
Qed.

End FixedWidth.
End Qz814.

Module Qz815.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Definition ssz_count_guard(p:prog 64):=match p with Seq g _=>g|_=>panLang.Skip end.
Definition ssz_count_rest(p:prog 64):=match p with Seq _ q=>q|_=>panLang.Skip end.
Lemma count_guard_locals {F}(s t:state 64 F) g arg:evaluate(If g(discard "ssz_fail"[arg])panLang.Skip,s)=(None,t) ->locals t=locals s.
Proof. intro E;destruct(if_normal_side _ _ _ _ _ E) as[Call|Skip];[exact(proj1(discard_done _ _ _ _ Call))|rewrite evaluate_eqn in Skip;cbn [evaluate_body] in Skip;injection Skip as <-;reflexivity]. Qed.
Theorem fixed_list_count_answer {F}(s t:state 64 F) bytes stride ret:
code s=guest_table ->has_word s(strlit "len")bytes ->has_word s(strlit "sz")(n2w stride) ->0<stride<=192 ->
evaluate(function_body guestFn_ssz_fixed_list_count,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(w2n bytes/stride)).
Proof.
intros C Len Size Width E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Body & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Size,Len in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(guest_divide_fixed_width stride Width en z bytes val eq_refl eq_refl Body) as -> end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end.
destruct(returning_sequence (ssz_count_guard fixed_count_tail) _ _ _ _ eq_refl Tail) as(u & G1 & Suffix).
destruct(returning_sequence (ssz_count_guard(ssz_count_rest fixed_count_tail)) _ _ _ _ eq_refl Suffix) as(y & G2 & End).
assert(L:locals y=locals b) by(exact(eq_trans(count_guard_locals u y _ _ G2)(count_guard_locals b u _ _ G1))).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End.
unfold b in End;cbn [set_var set_locals locals] in End;rewrite FLOOKUP_UPDATE in End.
change((if size_of_sh_with_ctxt (structs y) One<=?32 then (Some(panSem.Return(ValWord(n2w(w2n bytes/stride):word 64))),empty_locals y) else (Some Error,y))=(Some(panSem.Return ret),last)) in End;destruct(_<=?_) in End;[injection End as <- _;reflexivity|discriminate].
Qed.
End Qz815.

Module Qz816.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Definition prior_offset_addr:exp 64:=Op Sub[indexed_address(strlit "offs")(strlit "i")8;panLang.Const(n2w 8)].
Lemma checked_adjacent_offsets {F}(s t:state 64 F) offs j:
code s=guest_table ->has_word s(strlit "offs")offs ->has_word s(strlit "i")(n2w(j+1)) ->j<1073741824 ->
evaluate(offset_step,s)=(None,t) ->exists prev cur,
memory s(indexed_word offs(n2w j)8)=panSem.Word prev /\memory s(indexed_word offs(n2w(j+1))8)=panSem.Word cur /\w2n prev<=w2n cur.
Proof.
intros C O I Small E;change(evaluate(Dec(strlit "o") One (panLang.Load One(indexed_address(strlit "offs")(strlit "i")8))(Seq(If range_guard(discard "ssz_fail"[panLang.Const(n2w 10)]) panLang.Skip)after_offset_range),s)=(None,t)) in E.
destruct(normal_decl _ _ _ _ _ _ E) as(v & last & Read & Run & _);destruct(scalar_load_word _ _ _ Read) as(cur & ->).
destruct(seq_done _ _ _ _ Run) as(u & Gate & Rest);set(en:=set_var(strlit "o")(ValWord cur)s) in *.
pose proof(normal_ssz_failure_guard en u range_guard (n2w 10) C Gate) as Pass.
rewrite evaluate_eqn in Gate;cbn [evaluate_body] in Gate;rewrite Pass in Gate;change(evaluate(panLang.Skip,en)=(None,u)) in Gate;
rewrite evaluate_eqn in Gate;cbn [evaluate_body] in Gate;injection Gate as <-.
destruct(seq_done _ _ _ _ Rest) as(y & Guard & Bump).
assert(Id:has_word en(strlit "i")(n2w(j+1))) by(apply bind_other;[discriminate|exact I]).
assert(Base:has_word en(strlit "offs")offs) by(apply bind_other;[discriminate|exact O]).
assert(Positive:eval en(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 1))).
{ cbn [loc eval];rewrite Id;cbn [asm.word_cmp ValWord];rewrite word_lt_Zs;change(Zs(n2w 0:word 64)) with 0%Z;unfold Zs;
rewrite w2n_n2w,N.mod_small by(change(dimword 64) with 18446744073709551616;lia);change(INT_MIN 64) with 9223372036854775808;
destruct(N.leb_spec 9223372036854775808 (j+1));[lia|];destruct(Z.ltb_spec 0 (Z.of_N(j+1)));[reflexivity|lia]. }
change(evaluate(If(Cmp Less(panLang.Const(n2w 0))(loc "i"))(If(Cmp Lower(loc "o")(panLang.Load One prior_offset_addr))
(discard "ssz_fail"[panLang.Const(n2w 11)])panLang.Skip)panLang.Skip,en)=(None,y)) in Guard.
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Positive in Guard.
pose proof(normal_ssz_failure_guard en y _ (n2w 11) C Guard) as Good.
assert(Cur:has_word en(strlit "o")cur) by apply bind_same.
change(match eval en(loc "o"),eval en(panLang.Load One prior_offset_addr) with
|Some(Val(Word x)),Some(Val(Word z))=>Some(ValWord(if (x<+z)%w then (n2w 1:word 64) else n2w 0))|_,_=>None end=Some(ValWord(n2w 0))) in Good.
change(eval en(loc "o")=Some(ValWord cur)) in Cur;rewrite Cur in Good.
destruct(eval en(panLang.Load One prior_offset_addr)) as[[[prev]| | ]|] eqn:P;try discriminate Good.
cbn [ValWord] in Good.
rewrite word_lo_w2n in Good;destruct(N.ltb_spec(w2n cur)(w2n prev));[discriminate Good|].
assert(Addr:eval en prior_offset_addr=Some(ValWord(indexed_word offs(n2w j)8))).
{ unfold prior_offset_addr;cbn [eval extra.OPT_MMAP];fold(eval en(indexed_address(strlit "offs")(strlit "i")8)).
rewrite(indexed_eval _ _ _ _ _ _ Base Id);change(Some(ValWord(indexed_word offs(n2w(j+1))8-n2w 8)%w)=Some(ValWord(indexed_word offs(n2w j)8)));unfold indexed_word;rewrite <-word_add_n2w;do 2 f_equal;stack_removeProof.wring. }
exists prev,cur;split;[exact(read_cell_word en _ _ _ Addr P)|split;[exact(read_cell_word s _ _ _ (indexed_eval _ _ _ _ _ _ O I) Read)|lia]].
Qed.
End Qz816.

Module Qz817.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Definition ordered_offset_pair {F}(s:state 64 F) offs k:=exists prev cur,
memory s(indexed_word offs(n2w k)8)=panSem.Word prev /\memory s(indexed_word offs(n2w(k+1))8)=panSem.Word cur /\w2n prev<=w2n cur.
Theorem offset_loop_order {F} offs fixed len n k:forall j(s t:state 64 F),code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->has_word s(strlit "len")len ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "i")(n2w j) ->j<=k+1<n ->n<1073741824 ->evaluate(checked_offset_loop,s)=(None,t) ->ordered_offset_pair s offs k.
Proof.
intros j s;remember(clock s) as fuel;revert j s Heqfuel;induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros j s -> t C O Fix L N I Bounds Small Run.
unfold checked_offset_loop in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite(offset_guard_value s j n I N ltac:(lia) Small),(proj2(N.ltb_lt j n) ltac:(lia)) in Run.
cbn [ValWord negb] in Run;change(bool_decide((n2w 1:word 64)=n2w 0)) with false in Run;cbn [negb] in Run.
destruct(clock s=?0) eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(offset_step,dec_clock s)) as[[r|]u] eqn:Row in Run.
{ pose proof(ordinary_or_raise_sound offset_step eq_refl _ _ _ Row) as Flow;destruct r;try discriminate Run;contradiction. }
destruct(N.eq_dec j (k+1)) as[->|Later];[exact(checked_adjacent_offsets (dec_clock s) u offs k C O I ltac:(lia) Row)|].
assert(Stay:forall key,Qz42.framed key offset_step=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key) by(intros key Q;exact(Qz42.framed_sound _ _ Q _ _ _ Row Logic.I)).
assert(Id:has_word u(strlit "i")(n2w(j+1))) by(pose proof(nested_stride_sound (strlit "i") offset_step 1 eq_refl (dec_clock s) _ I) as Inc;rewrite Row,word_add_n2w in Inc;exact Inc).
pose proof(evaluate_clock _ _ _ _ Row) as Time;change(clock u<=clock s-1) in Time.
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Row) C)).
assert(Transfer:forall key w,Qz42.framed key offset_step=true ->has_word s key w ->has_word u key w) by(intros key w Frame;unfold has_word;rewrite(Stay key Frame);auto).
destruct(IH(clock u) ltac:(lia) (j+1) u eq_refl t Cu (Transfer (strlit "offs") _ eq_refl O) (Transfer (strlit "fixed") _ eq_refl Fix) (Transfer (strlit "len") _ eq_refl L) (Transfer (strlit "n") _ eq_refl N) Id ltac:(lia) Small Run) as(prev & cur & Prev & Cur & Order).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 3) offset_step eq_refl (dec_clock s) u _ C Row) as D;exists prev,cur;rewrite <-(f_equal fst D:memory u=memory s);auto.
Qed.
Theorem installed_ssz_offset_order {F}(s t:state 64 F) offs fixed len n k ret:code s=guest_table ->
has_word s(strlit "offs")offs ->has_word s(strlit "fixed")fixed ->has_word s(strlit "len")len ->has_word s(strlit "n")(n2w n) ->k+1<n ->n<1073741824 ->
evaluate(offsets,s)=(Some(panSem.Return ret),t) ->ordered_offset_pair s offs k.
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
exact(offset_loop_order offs fixed len n k 0 en u C (Pass (strlit "offs") offs ltac:(discriminate) O) (Pass (strlit "fixed") fixed ltac:(discriminate) Fix) (Pass (strlit "len") len ltac:(discriminate) L) (Pass (strlit "n") (n2w n) ltac:(discriminate) N) ltac:(apply bind_same) ltac:(lia) Small Loop).
Qed.
End Qz817.

Module Qz818.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799 Qz815.
Import Qz35d Qz50 Qz7a4.
Definition request_keys:list(string*string):=[("o0","n0");("o1","n1");("o2","n2");("o3","n3");("o4","n4")].
Fixpoint emit_request_rows off (keys:list(string*string)):prog 64:=match keys with
|[]=>panLang.Return(loc "rq")
|(o,n)::xs=>Seq(panLang.Store(increment(strlit "rq")(n2w off))(add_locals "p" o))
(Seq(panLang.Store(increment(strlit "rq")(n2w(off+8)))(loc n))(emit_request_rows(off+16)xs)) end.
Definition installed_request_stores:=match find_binding(strlit "n4")(function_body guestFn_decode_requests) with
|Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example installed_request_rows:installed_request_stores=emit_request_rows 0 request_keys.
Proof. reflexivity. Qed.
Fixpoint request_rows_layout (mem:word 64->word_lab 64) rq base off (keys:list(string*string)) (v:string->word 64):Prop:=
match keys with []=>True|(o,n)::xs=>mem(rq+n2w off)%w=panSem.Word(base+v o)%w /\
mem(rq+n2w(off+8))%w=panSem.Word(v n) /\request_rows_layout mem rq base (off+16) xs v end.
Lemma emitted_request_rows_sound {F} keys:forall off (s t:state 64 F) rq base v ret,
has_word s(strlit "rq")rq ->has_word s(strlit "p")base ->
(forall o n,In(o,n)keys ->has_word s(strlit o)(v o) /\has_word s(strlit n)(v n)) ->
w2n rq+off+16*N.of_nat(List.length keys)<dimword 64 ->
evaluate(emit_request_rows off keys,s)=(Some(panSem.Return ret),t) ->
ret=ValWord rq /\request_rows_layout(memory t)rq base off keys v /\
forall a,w2n a<w2n rq+off ->memory t a=memory s a.
Proof.
induction keys as[|[o n] rest IH];intros off s t rq base v ret R P Values Fit Run.
- rewrite evaluate_eqn in Run;cbn [emit_request_rows loc evaluate_body eval] in Run;rewrite R in Run;destruct(_<=?_) in Run;[injection Run as <- <-;repeat split;auto|discriminate].
- destruct(return_after_store _ _ _ _ _ _ Run) as(u & Ptr & Tail);destruct(return_after_store _ _ _ _ _ _ Tail) as(z & Count & Rest).
destruct(Values o n (or_introl eq_refl)) as(O & Nw).
pose proof(proj1(store_keeps_bindings _ _ _ _ Ptr)) as L1;pose proof(proj1(store_keeps_bindings _ _ _ _ Count)) as L2.
assert(Ru:has_word u(strlit "rq")rq) by(unfold has_word;rewrite L1;exact R).
assert(Nu:has_word u(strlit n)(v n)) by(unfold has_word;rewrite L1;exact Nw).
destruct(stored_word _ _ _ _ _ _ (increment_eval _ _ _ _ R) (add_locals_eval s "p" o base (v o) P O) Ptr) as(_ & A & Other1).
destruct(stored_word u z _ (loc n) _ (v n) (increment_eval _ _ _ _ Ru) Nu Count) as(_ & B & Other2).
cbn [List.length] in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+16) z t rq base v ret ltac:(unfold has_word;rewrite L2,L1;exact R) ltac:(unfold has_word;rewrite L2,L1;exact P)
ltac:(intros x y InTail;unfold has_word;rewrite L2,L1;apply Values;right;exact InTail) ltac:(lia) Rest) as(Ret & Layout & Prior).
assert(X:w2n(rq+n2w off)%w=w2n rq+off) by(apply frame_slot_offset;lia).
assert(Y:w2n(rq+n2w(off+8))%w=w2n rq+(off+8)) by(apply frame_slot_offset;lia).
assert(D:(rq+n2w off)%w<>(rq+n2w(off+8))%w) by(intro Eq;apply(f_equal w2n) in Eq;lia).
split;[exact Ret|];split.
+ cbn [request_rows_layout];rewrite !Prior by lia;rewrite Other2 by exact D;auto.
+ intros a Lt;rewrite Prior by lia;rewrite Other2,Other1 by(intro Eq;apply(f_equal w2n) in Eq;lia);reflexivity.
Qed.
End Qz818.

Module Qz819.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Record count_binding:={lower_key:string;upper_key:string;count_key:string;record_width:N}.
Definition request_count_bindings:=[Build_count_binding "o0" "o1" "n0" 192;Build_count_binding "o1" "o2" "n1" 76;
Build_count_binding "o2" "o3" "n2" 116;Build_count_binding "o3" "o4" "n3" 184;Build_count_binding "o4" "len" "n4" 68].
Definition interval_bytes op:exp 64:=Op Sub[loc(upper_key op);loc(lower_key op)].
Definition bind_count op tail:=DecCall(strlit(count_key op))One(strlit "ssz_fixed_list_count")
[interval_bytes op;panLang.Const(n2w(record_width op));panLang.Const(n2w 9223372036854775807)]tail.
Fixpoint bind_counts ops tail:=match ops with []=>tail|op::xs=>bind_count op(bind_counts xs tail) end.
Definition request_count_stage:=match find_binding(strlit "n0")(function_body guestFn_decode_requests) with Some p=>p|None=>panLang.Skip end.
Example installed_request_counts:request_count_stage=bind_counts request_count_bindings installed_request_stores.
Proof. reflexivity. Qed.
Definition count_locals {F}(s:state 64 F) ready (v:string->word 64):=forall key,In key ready ->has_word s(strlit key)(v key).
Definition count_value (v:string->word 64) op:word 64:=n2w(w2n(v(upper_key op)-v(lower_key op))%w/record_width op).
Fixpoint count_checks ready (v:string->word 64) ops:Prop:=match ops with []=>True|op::xs=>
In(lower_key op)ready /\In(upper_key op)ready /\0<record_width op<=192 /\v(count_key op)=count_value v op /\
count_checks(count_key op::ready)v xs end.
Fixpoint bound_keys ready ops:=match ops with []=>ready|op::xs=>bound_keys(count_key op::ready)xs end.
Theorem bound_counts_sound {F} ops:forall ready v tail (s t:state 64 F) ret,
code s=guest_table ->count_locals s ready v ->count_checks ready v ops ->
evaluate(bind_counts ops tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),code b=guest_table /\count_locals b(bound_keys ready ops)v /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
induction ops as[|op xs IH];intros ready v tail s t ret C Locals Tests E.
- exists s,t;auto.
- destruct Tests as(Lo & Hi & Width & Ans & Next).
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(V:eval s(interval_bytes op)=Some(ValWord(v(upper_key op)-v(lower_key op))%w)).
{ cbn [interval_bytes loc eval extra.OPT_MMAP];rewrite(Locals _ Hi),(Locals _ Lo);reflexivity. }
cbn [extra.OPT_MMAP] in Args;rewrite V in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(function_body guestFn_ssz_fixed_list_count,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(fixed_list_count_answer en z _ (record_width op) val C eq_refl eq_refl Width Call) as A end.
change(val=ValWord(count_value v op)) in A;rewrite <-Ans in A;subst val.
lazymatch type of Run with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(L:count_locals b(count_key op::ready)v).
{ intros key [<-|K];[apply bind_same|];destruct(decide(key=count_key op)) as[->|Ne];[apply bind_same|].
apply bind_other;[intro Eq;injection Eq;congruence|exact(Locals _ K)]. }
exact(IH _ _ _ b last ret (eq_trans(evaluate_code_invariant _ _ _ _ Call) C) L Next Run).
Qed.
End Qz819.

Module Qz81a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Definition offset_locals:list string:=["rq";"p";"len";"o0";"o1";"o2";"o3";"o4"].
Definition counted_values (v:string->word 64) k:=match List.find(fun op=>bool_decide(k=count_key op))request_count_bindings with
|Some op=>count_value v op|None=>v k end.
Lemma count_environment_ready v:count_checks offset_locals (counted_values v) request_count_bindings.
Proof. cbn [count_checks request_count_bindings];repeat split;try reflexivity;try (cbn [offset_locals lower_key upper_key count_key List.In];tauto);try (cbn [record_width];lia). Qed.
Lemma retained_offset_values v k:In k offset_locals ->counted_values v k=v k.
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];reflexivity. Qed.
Theorem installed_request_table {F}(s t:state 64 F) v ret:
code s=guest_table ->count_locals s offset_locals v ->w2n(v "rq")+80<dimword 64 ->
evaluate(request_count_stage,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(v "rq") /\request_rows_layout(memory t)(v "rq")(v "p")0 request_keys(counted_values v).
Proof.
intros C L Room E;rewrite installed_request_counts in E.
destruct(bound_counts_sound request_count_bindings offset_locals (counted_values v) installed_request_stores s t ret C
ltac:(intros key K;rewrite(retained_offset_values v key K);exact(L key K)) (count_environment_ready v) E)
as(b & fin & _ & Loc & Stores & Mem);rewrite installed_request_rows in Stores.
assert(R:has_word b(strlit "rq")(v "rq")) by(apply (Loc "rq");cbn;tauto).
assert(P:has_word b(strlit "p")(v "p")) by(apply (Loc "p");cbn;tauto).
assert(Fields:forall o n,In(o,n)request_keys ->has_word b(strlit o)(counted_values v o) /\has_word b(strlit n)(counted_values v n)).
{ intros o n Member;destruct Member as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;split;apply Loc;cbn;tauto. }
destruct(emitted_request_rows_sound request_keys 0 b fin (v "rq") (v "p") (counted_values v) ret R P Fields
ltac:(change(w2n(v "rq")+0+80<dimword 64);lia) Stores) as(Answer & Table & _);rewrite <-Mem;exact(conj Answer Table).
Qed.
Lemma count_lookup_in_layout mem rq base off keys v:request_rows_layout mem rq base off keys v ->
forall k o n,List.nth_error keys k=Some(o,n) ->
mem(rq+n2w(off+16*N.of_nat k+8))%w=panSem.Word(v n).
Proof.
revert off;induction keys as[|[o0 n0] tail IH];intros off Table [|k] o n At;try discriminate At.
- injection At as <- <-;replace(off+16*N.of_nat O+8) with(off+8) by (change(N.of_nat O) with 0;lia);exact(proj1(proj2 Table)).
- rewrite Nat2N.inj_succ;replace(off+16*N.succ(N.of_nat k)+8) with(off+16+16*N.of_nat k+8) by lia;
exact(IH _ (proj2(proj2 Table)) _ _ _ At).
Qed.
End Qz81a.

Module Qz81b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Definition offset_rows:list(string*N):=[("o0",0);("o1",8);("o2",16);("o3",24);("o4",32)].
Definition scratch_field off:exp 64:=if off=?0 then Var Global(strlit "ssz_offs") else
Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w off)].
Fixpoint bind_request_offsets rows tail:prog 64:=match rows with []=>tail|(k,off)::xs=>
Dec(strlit k)One(panLang.Load One(scratch_field off))(bind_request_offsets xs tail) end.
Example installed_offset_bindings:request_record_fields=bind_request_offsets offset_rows request_count_stage.
Proof. reflexivity. Qed.
Lemma scratch_field_address {F}(s:state 64 F) scratch off:
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
eval s(scratch_field off)=Some(ValWord(scratch+n2w off)%w).
Proof. intro G;unfold scratch_field;destruct(N.eqb_spec off 0) as[->|Ne].
- rewrite(proj1 WORD_ADD_0);exact G.
- cbn [eval extra.OPT_MMAP];rewrite G;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Fixpoint offset_keys ready (rows:list(string*N)):=match rows with []=>ready|(k,_)::xs=>offset_keys(k::ready)xs end.
Lemma bind_offsets_sound {F} rows:forall ready v tail (s t:state 64 F) scratch ret,
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->count_locals s ready v ->
(forall k off,In(k,off)rows ->memory s(scratch+n2w off)%w=panSem.Word(v k)) ->
evaluate(bind_request_offsets rows tail,s)=(Some(panSem.Return ret),t) ->
exists(b fin:state 64 F),code b=guest_table /\count_locals b(offset_keys ready rows)v /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory fin=memory t.
Proof.
induction rows as[|[k off] xs IH];intros ready v tail s t scratch ret C G L Cells E.
- exists s,t;auto.
- destruct(returned_decl _ _ _ _ _ _ _ E) as(val & z & Read & Tail & ->).
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word _ _ _ _ (scratch_field_address s scratch off G) Read) as Cell.
rewrite(Cells k off (or_introl eq_refl)) in Cell;injection Cell as <-.
set(b:=set_var(strlit k)(ValWord(v k))s).
assert(Lb:count_locals b(k::ready)v).
{ intros key [<-|K];[apply bind_same|];destruct(decide(key=k)) as[->|Ne];[apply bind_same|apply bind_other;[intro Eq;injection Eq;congruence|exact(L _ K)]]. }
exact(IH (k::ready) v tail b z scratch ret C G Lb (fun name d InTail=>Cells name d (or_intror InTail)) Tail).
Qed.
Theorem returned_request_fields {F}(s t:state 64 F) scratch v ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->count_locals s ["rq";"p";"len"] v ->
(forall k off,In(k,off)offset_rows ->memory s(scratch+n2w off)%w=panSem.Word(v k)) ->w2n(v "rq")+80<dimword 64 ->
evaluate(request_record_fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(v "rq") /\request_rows_layout(memory t)(v "rq")(v "p")0 request_keys(counted_values v).
Proof.
intros C G L Cells Room E;rewrite installed_offset_bindings in E.
destruct(bind_offsets_sound offset_rows ["rq";"p";"len"] v request_count_stage s t scratch ret C G L Cells E) as(b & fin & Cb & Vars & Body & End).
rewrite <-End;refine(installed_request_table b fin v ret Cb _ Room Body).
intros k M;apply Vars;cbn [offset_keys offset_rows offset_locals List.In] in *;tauto.
Qed.
End Qz81b.

Module Qz81c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799 Qz815.
Definition request_strides:list N:=[192;76;116;184;68].
Definition request_interval {F}(s:state 64 F) offs (len:word 64) k lo hi:=
memory s(indexed_word offs(n2w k)8)=panSem.Word lo /\
(if k=?4 then hi=len else memory s(indexed_word offs(n2w(k+1))8)=panSem.Word hi).
Theorem validated_request_intervals {F}(s t:state 64 F) offs len ret:
code s=guest_table ->has_word s(strlit "offs")offs ->has_word s(strlit "fixed")(n2w 20) ->has_word s(strlit "len")len ->
has_word s(strlit "n")(n2w 5) ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->
forall k,k<5 ->exists lo hi,request_interval s offs len k lo hi /\w2n lo<=w2n hi<=w2n len /\
w2n(hi-lo)%w=w2n hi-w2n lo.
Proof.
intros C O X L N E k K.
destruct(installed_ssz_offset_range s t offs (n2w 20) len 5 k ret C O X L N K ltac:(lia) E) as(lo & Read & Lo).
destruct(N.eqb_spec k 4) as[->|NE].
- exists lo,len;split;[exact(conj Read eq_refl)|split;[lia|apply word_sub_w2n,WORD_LS;lia]].
- destruct(installed_ssz_offset_order s t offs (n2w 20) len 5 k ret C O X L N ltac:(lia) ltac:(lia) E) as(prev & hi & P & H & Ordered).
rewrite Read in P;injection P as <-.
destruct(installed_ssz_offset_range s t offs (n2w 20) len 5 (k+1) ret C O X L N ltac:(lia) ltac:(lia) E) as(last & R & Range);rewrite H in R;injection R as <-.
exists lo,hi;split;[unfold request_interval;rewrite(proj2(N.eqb_neq k 4) NE);auto|split;[lia|apply word_sub_w2n,WORD_LS;lia]].
Qed.
End Qz81c.

Module Qz81d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Definition request_word(mem:word 64->word_lab 64)(scratch:word 64) k:=match mem(indexed_word scratch(n2w k)8) with panSem.Word w=>w end.
Definition request_inputs mem scratch (rq base len:word 64)(key:string):word 64:=
if bool_decide(key="rq") then rq else if bool_decide(key="p") then base else if bool_decide(key="len") then len else
if bool_decide(key="o0") then request_word mem scratch 0 else if bool_decide(key="o1") then request_word mem scratch 1 else
if bool_decide(key="o2") then request_word mem scratch 2 else if bool_decide(key="o3") then request_word mem scratch 3 else request_word mem scratch 4.
Definition valid_request_workspace(mem:word 64->word_lab 64) scratch (len:word 64):=forall k,k<5 ->
let lo:=request_word mem scratch k in let hi:=if k=?4 then len else request_word mem scratch(k+1) in
mem(indexed_word scratch(n2w k)8)=panSem.Word lo /\w2n lo<=w2n hi<=w2n len.
Lemma checked_request_workspace {F}(s t:state 64 F) scratch len ret:code s=guest_table ->
has_word s(strlit "offs")scratch ->has_word s(strlit "fixed")(n2w 20) ->has_word s(strlit "len")len ->
has_word s(strlit "n")(n2w 5) ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->valid_request_workspace(memory s)scratch len.
Proof.
intros C O X L N E k K;destruct(validated_request_intervals s t scratch len ret C O X L N E k K) as(lo & hi & (Read & Last) & Range & _).
unfold request_word;rewrite Read;destruct(k=?4);[rewrite Last in Range|rewrite Last];auto.
Qed.
Lemma workspace_fields mem scratch rq base len:valid_request_workspace mem scratch len ->
forall k off,In(k,off)offset_rows ->mem(scratch+n2w off)%w=panSem.Word(request_inputs mem scratch rq base len k).
Proof. intros Valid key off H;destruct H as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-.
- exact(proj1(Valid 0 ltac:(lia))).
- exact(proj1(Valid 1 ltac:(lia))).
- exact(proj1(Valid 2 ltac:(lia))).
- exact(proj1(Valid 3 ltac:(lia))).
- exact(proj1(Valid 4 ltac:(lia))).
Qed.
Definition bounded_request_table(mem:word 64->word_lab 64)(rq:word 64):=forall k width,
List.nth_error request_strides k=Some width ->exists n,mem(rq+n2w(16*N.of_nat k+8))%w=panSem.Word(n2w n) /\n<=2^32/width.
Lemma request_quotient_range (lo hi len:word 64) width:w2n lo<=w2n hi<=w2n len ->w2n len<=2^32 ->
w2n(hi-lo)%w/width<=2^32/width.
Proof. intros B C;rewrite word_sub_w2n by(apply WORD_LS;lia);apply N.Div0.div_le_mono;lia. Qed.
Lemma layout_counts_bounded mem scratch rq base len final:valid_request_workspace mem scratch len ->w2n len<=2^32 ->
request_rows_layout final rq base 0 request_keys(counted_values(request_inputs mem scratch rq base len)) ->bounded_request_table final rq.
Proof.
intros Valid Cap Table [|[|[|[|[|k]]]]] width W;try (destruct k;discriminate W);injection W as <-.
- pose proof(count_lookup_in_layout final rq base 0 request_keys _ Table 0%nat "o0" "n0" eq_refl) as Cell.
exists(w2n(request_word mem scratch 1-request_word mem scratch 0)%w/192);split;[exact Cell|exact(request_quotient_range _ _ len 192 (proj2(Valid 0 ltac:(lia))) Cap)].
- pose proof(count_lookup_in_layout final rq base 0 request_keys _ Table 1%nat "o1" "n1" eq_refl) as Cell.
exists(w2n(request_word mem scratch 2-request_word mem scratch 1)%w/76);split;[exact Cell|exact(request_quotient_range _ _ len 76 (proj2(Valid 1 ltac:(lia))) Cap)].
- pose proof(count_lookup_in_layout final rq base 0 request_keys _ Table 2%nat "o2" "n2" eq_refl) as Cell.
exists(w2n(request_word mem scratch 3-request_word mem scratch 2)%w/116);split;[exact Cell|exact(request_quotient_range _ _ len 116 (proj2(Valid 2 ltac:(lia))) Cap)].
- pose proof(count_lookup_in_layout final rq base 0 request_keys _ Table 3%nat "o3" "n3" eq_refl) as Cell.
exists(w2n(request_word mem scratch 4-request_word mem scratch 3)%w/184);split;[exact Cell|exact(request_quotient_range _ _ len 184 (proj2(Valid 3 ltac:(lia))) Cap)].
- pose proof(count_lookup_in_layout final rq base 0 request_keys _ Table 4%nat "o4" "n4" eq_refl) as Cell.
exists(w2n(len-request_word mem scratch 4)%w/68);split;[exact Cell|exact(request_quotient_range _ _ len 68 (proj2(Valid 4 ltac:(lia))) Cap)].
Qed.
End Qz81d.

Module Qz81e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Lemma request_check_validates {F}(s t:state 64 F) scratch len:code s=guest_table ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->has_word s(strlit "len")len ->
evaluate(request_offsets_call,s)=(None,t) ->valid_request_workspace(memory s)scratch len.
Proof.
intros C G Len E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Body & _).
cbn [extra.OPT_MMAP eval] in Args;rewrite Len,G in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ssz_check_offsets")=Some([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>exact(checked_request_workspace en z scratch len rv C eq_refl eq_refl eq_refl eq_refl Body) end.
Qed.
Lemma allocated_request_counts {F}(s t:state 64 F) scratch hp base len ret:mapped s ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
has_word s(strlit "p")base ->has_word s(strlit "len")len ->w2n len<=2^32 ->valid_request_workspace(memory s)scratch len ->
evaluate(allocate_requests,s)=(Some(panSem.Return ret),t) ->ret=ValWord hp /\bounded_request_table(memory t)hp.
Proof.
intros M Hp Fit Sc P Len Cap Valid E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Alloc & Tail & ->).
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w 80) val (proj1 M) eq_refl Alloc) as(ptr & Ptr & Room & Limit & -> & Mem & G) end.
change(heap_ptr_at s ptr) in Ptr;unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-;specialize(Room Fit);change(w2n hp+80<=w2n(heap_next hp(n2w 80))) in Room.
lazymatch type of Tail with evaluate(_,?en)=_=>set(b:=en) in * end.
set(v:=request_inputs(memory s)scratch hp base len).
assert(B:memory b=memory s) by exact Mem.
assert(Sb:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch)) by(unfold b;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;exact Sc).
assert(Vars:count_locals b ["rq";"p";"len"] v).
{ intros k [<-|[<-|[<-|[]]]];unfold b;[apply bind_same|apply bind_other;[discriminate|exact P]|apply bind_other;[discriminate|exact Len]]. }
destruct(returned_request_fields b last scratch v ret (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)) Sb Vars
ltac:(rewrite B;apply workspace_fields;exact Valid) ltac:(change(w2n hp+80<dimword 64);pose proof(w2n_lt(heap_next hp(n2w 80)));lia) Tail) as(Answer & Layout).
split;[exact Answer|exact(layout_counts_bounded (memory s)scratch hp base len (memory last) Valid Cap Layout)].
Qed.
End Qz81e.

Module Qz81f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Lemma request_list_call_frame {F}(s t:state 64 F) kind src count stride dest hp scratch out n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^32 ->w2n scratch+32<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(discard "htr_request_list"[kind;src;count;stride;dest],s)=(None,t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit Sc O Nw Cap Safe Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s kind),(eval s src),(eval s stride);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_request_list")=Some([(strlit "kind",One);(strlit "p",One);(strlit "n",One);(strlit "sz",One);(strlit "out",One)],(request_list_hash,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(request_list_frame en z hp scratch out n rv M H Fit _ _ Cap Sc Safe Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz81f.

Module Qz820.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz454 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz170 Qz414.
Import alignment.
Import Qz7ea Qz7eb.
Import Qz7ec Qz72f Qz2af Qz35d.
Import Qz7ef.
Definition active_guard:=Cmp Less(loc "i")(loc "n").
Definition active_index:=panLang.Shift ast.Lsr(loc "i")(panLang.Const(n2w 3)).
Definition active_address:=Op Add[loc "act";active_index].
Definition active_value:=Op Or[LoadByte active_address;panLang.Shift ast.Lsl(panLang.Const(n2w 1))(Op And[loc "i";panLang.Const(n2w 7)])].
Definition set_active:=StoreByte active_address active_value.
Definition next_active:prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition active_loop:=While active_guard(Seq set_active next_active).
Lemma active_byte_eval {F}(s:state 64 F) base i:has_word s(strlit "act")base ->has_word s(strlit "i")(n2w i) ->
i<dimword 64 ->eval s active_address=Some(ValWord(base+n2w(i/8))%w).
Proof.
intros A I Fit;assert(V:eval s active_index=Some(ValWord(n2w(i/8)))).
{ cbn [active_index eval loc];rewrite I;change(Some(ValWord(word_lsr(n2w i:word 64)3))=Some(ValWord(n2w(i/8)))).
rewrite word_lsr_n2w_div,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
cbn [active_address eval extra.OPT_MMAP loc];rewrite A,V;change(Some(ValWord(base+(n2w(i/8)+n2w 0))%w)=Some(ValWord(base+n2w(i/8))%w));rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Theorem active_mask_range {F}(s t:state 64 F) base n:has_word s(strlit "act")base ->
has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")(n2w n) ->n<=256 ->
w2n base+32<=dimword 64 ->evaluate(active_loop,s)=(None,t) ->unchanged_around_bytes s t(w2n base)32.
Proof.
intros A I Nw Cap Fit E a Sep;set(P:=fun x:state 64 F=>has_word x(strlit "act")base /\has_word x(strlit "n")(n2w n) /\
memory x a=memory s a /\exists i,i<=n /\has_word x(strlit "i")(n2w i)).
assert(S:P s) by(unfold P;split;[exact A|];split;[exact Nw|];split;[reflexivity|exists 0;split;[lia|exact I]]).
assert(T:P t).
{ refine(normal_guarded_while P active_guard (Seq set_active next_active) eq_refl _ s t S E).
intros x u w (Ax & Nx & Old & i & Small & Ix) G Nz Step.
assert(Bi:w2n(n2w i:word 64)=i) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
assert(Bn:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
pose proof(small_signed_lt x _ _ _ _ _ Ix Nx ltac:(rewrite Bi;change(INT_MIN 64) with 9223372036854775808;lia) ltac:(rewrite Bn;change(INT_MIN 64) with 9223372036854775808;lia) G Nz) as Less;rewrite Bi,Bn in Less.
destruct(seq_done _ _ _ _ Step) as(z & Store & Inc).
destruct(byte_write_range active_address active_value (dec_clock x) z (base+n2w(i/8))%w (w2n base) 32
(active_byte_eval (dec_clock x) base i Ax Ix ltac:(change(dimword 64) with 18446744073709551616;lia))
ltac:(rewrite frame_slot_offset by lia;lia) Store) as(L & _ & W).
assert(Iz:has_word z(strlit "i")(n2w i)) by(unfold has_word;rewrite L;exact Ix).
rewrite evaluate_eqn in Inc;cbn [next_active evaluate_body] in Inc;rewrite(increment_eval z _ _ (n2w 1) Iz),word_add_n2w in Inc.
destruct(is_valid_value _ _ _ _) in Inc;[injection Inc as <-|discriminate Inc].
split;[unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Ax|].
split;[unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Nx|].
split;[exact(eq_trans(W a Sep)Old)|exists(i+1);split;[lia|unfold has_word;cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]. }
exact(proj1(proj2(proj2 T))).
Qed.
End Qz820.

Module Qz821.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz454 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz170 Qz414.
Import alignment.
Import Qz7ea Qz7eb.
Import Qz72f Qz2af Qz35d.

Import Qz7f3 Qz7f4 Qz7f2.

Import Qz13 Qz1d Qz7ec Qz7ef Qz7fe.
Import Qz820 Qz801 Qz80f Qz800 Qz7f5 Qz804.
Definition combine_active:=discard "sha256_pair"[loc "tmp";loc "act";loc "out"].
Definition write_active:=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq active_loop(Seq combine_active release_return)).
Definition active_tail:=Dec(strlit "act")One(increment(strlit "tmp")(n2w 32))
(Seq(dynamic_clear(loc "act")(panLang.Const(n2w 32)))write_active).
Lemma container_active_frame {F}(s t:state 64 F) tmp out n ret:code s=guest_table ->has_word s(strlit "tmp")tmp ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=256 ->w2n tmp+64<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(active_tail,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t tmp out.
Proof.
intros C Tmp O Nw Cap Fit Room E.
destruct(returned_decl _ _ _ _ _ _ _ E) as(v & fin & Val & Body & ->);rewrite(increment_eval s _ _ (n2w 32) Tmp) in Val;injection Val as <-.
set(act:=(tmp+n2w 32)%w) in *;assert(Off:w2n act=w2n tmp+32) by(unfold act;apply frame_slot_offset;lia).
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x) in * end.
assert(Ab:has_word b(strlit "act")act) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence (dynamic_clear(loc "act")(panLang.Const(n2w 32))) _ _ _ _ eq_refl Body) as(u & Clear & Next).
destruct(dynamic_clear_range b u (loc "act")(panLang.Const(n2w 32)) act 32 C Ab eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Clear) as(Lu & _ & W0).
destruct(returned_decl _ _ _ _ _ _ _ Next) as(i & last & [= <-] & Runs & ->).
destruct(seq_return_after active_loop _ _ _ _ (fun x z v X=>byte_flow_sound active_loop eq_refl x z _ X) Runs) as(z & Loop & Rest).
lazymatch type of Loop with evaluate(_,?x)=_=>set(entry:=x) in * end.
assert(Ae:has_word entry(strlit "act")act) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Ab).
assert(Ne:has_word entry(strlit "n")(n2w n)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Oe:has_word entry(strlit "out")out) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(Ie:has_word entry(strlit "i")(n2w 0)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(active_mask_range entry z act n Ae Ie Ne Cap ltac:(lia) Loop) as W1.
assert(Oz:has_word z(strlit "out")out) by(unfold has_word;rewrite(checkpoint_slot_sound (strlit "out")active_loop eq_refl _ _ _ Loop Logic.I);exact Oe).
destruct(returning_sequence combine_active _ _ _ _ eq_refl Rest) as(y & Hash & End).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl End) as(v & Rel & R).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Loop)(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)) as Cz.
pose proof(sha_pair_call_frame z y (loc "tmp")(loc "act")(loc "out")out Cz Oz Room Hash) as W2.
intros a Old D;assert(S:w2n a+8<=w2n act) by lia.
change(memory last a=memory s a);rewrite(return_zero_state _ _ _ R);change(memory v a=memory s a).
rewrite(release_mark_memory y v (eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cz) Rel),(W2 a D),(W1 a (or_introl S));exact(W0 a (or_introl S)).
Qed.
Definition container_chunks:=discard "merkleize_progressive"[loc "ch";loc "n";loc "tmp"].
Definition container_allocation:=DecCall(strlit "tmp")One(strlit "alloc")[panLang.Const(n2w 64)](Seq container_chunks active_tail).
Theorem progressive_container_frame {F}(s t:state 64 F) hp out n ret:mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=256 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_pcontainer,s)=(Some(panSem.Return ret),t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(hash_mark_binding s t container_allocation hp ret M H E) as(b & fin & Mb & Lb & Db & B & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(hash_allocate_binding b fin (strlit "tmp")(panLang.Const(n2w 64)) _ 64 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity) eq_refl B)
as(c & last & Mc & Lc & Mem & Hc & TempRoom & Limit & Body & End2).
assert(Tc:has_word c(strlit "tmp")hp) by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Nc:has_word c(strlit "n")(n2w n)) by(unfold has_word;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Nw).
assert(Oc:has_word c(strlit "out")out) by(unfold has_word;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
destruct(returning_sequence container_chunks _ _ _ _ eq_refl Body) as(u & Chunks & Tail).
pose proof(w2n_lt(heap_next hp(n2w 64))) as Size.
pose proof(progressive_call_frame c u (loc "ch")(loc "n")(loc "tmp") _ hp n Mc Hc Limit Tc Nc ltac:(change(2^32) with 4294967296;lia) ltac:(lia) Chunks) as W.
pose proof(proj1(discard_done _ _ _ _ Chunks)) as L.
assert(Tu:has_word u(strlit "tmp")hp) by(unfold has_word;rewrite L;exact Tc).
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite L;exact Oc).
assert(Nu:has_word u(strlit "n")(n2w n)) by(unfold has_word;rewrite L;exact Nc).
pose proof(container_active_frame u last hp out n ret (eq_trans(evaluate_code_invariant _ _ _ _ Chunks)(proj1 Mc)) Tu Ou Nu Cap ltac:(lia) Room Tail) as Fm.
intros a Old D;rewrite End,End2,(Fm a Old D),(W a ltac:(lia) (or_introl Old)),Mem,(f_equal fst Db:memory b=memory s);reflexivity.
Qed.
End Qz821.

Module Qz822.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Definition request_read off:=panLang.Load One(increment(strlit "rq")(n2w off)).
Definition request_slot k:exp 64:=if k=?0 then loc "ch" else increment(strlit "ch")(n2w(32*k)).
Definition request_hash_row k width:=discard "htr_request_list"[panLang.Const(n2w k);request_read(16*k);
request_read(16*k+8);panLang.Const(n2w width);request_slot k].
Fixpoint request_hash_rows k widths tail:=match widths with []=>tail|w::ws=>Seq(request_hash_row k w)(request_hash_rows(k+1)ws tail) end.
Definition finish_requests:=discard "htr_pcontainer"[loc "ch";panLang.Const(n2w 5);loc "out"].
Definition request_hash_program:=function_body guestFn_htr_requests.
Example request_hash_shape:request_hash_program=reserve_hash_record(strlit "ch")(Panop Mul[panLang.Const(n2w 5);panLang.Const(n2w 32)])
(request_hash_rows 0 request_strides(Seq finish_requests release_return)).
Proof. reflexivity. Qed.
Lemma request_stride_index k w:List.nth_error request_strides k=Some w ->N.of_nat k<5 /\0<w.
Proof. intros S;destruct k as[|[|[|[|[|k]]]]];try (destruct k;discriminate S);injection S as <-;vm_compute;auto. Qed.
Lemma request_slot_value {F}(s:state 64 F) k ch:has_word s(strlit "ch")ch ->
eval s(request_slot k)=Some(ValWord(ch+n2w(32*k))%w).
Proof. intro H;unfold request_slot;destruct(N.eqb_spec k 0) as[->|NZ];[change(32*0) with 0;rewrite(proj1 WORD_ADD_0);exact H|apply increment_eval;exact H]. Qed.
Lemma request_hash_row_frame {F}(s t:state 64 F) k width hp rq ch scratch:
List.nth_error request_strides k=Some width ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->
has_word s(strlit "ch")ch ->has_word s(strlit "rq")rq ->w2n rq+80<=w2n ch ->w2n rq+80<=w2n hp ->
w2n ch+160<=dimword 64 ->bounded_request_table(memory s)rq ->
evaluate(request_hash_row(N.of_nat k)width,s)=(None,t) ->
bounded_request_table(memory t)rq /\prior_hash_cell s t hp scratch (ch+n2w(32*N.of_nat k))%w.
Proof.
intros Width M H Hi Sc Low Ch R Slots Heap Fit Table Run.
destruct(request_stride_index k width Width) as(K & Pos);destruct(Table k width Width) as(n & Cell & Bound).
set(j:=N.of_nat k) in *;set(addr:=increment(strlit "rq")(n2w(16*j+8))).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & rv & z & Args & _).
cbn [extra.OPT_MMAP] in Args;change(request_read(16*j+8)) with (panLang.Load One addr) in Args.
destruct(eval s(panLang.Const(n2w j))), (eval s(request_read(16*j))), (eval s(panLang.Load One addr)) as[val|] eqn:Read;try discriminate Args.
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w(16*j+8)) R) Read) as Actual.
rewrite Cell in Actual;injection Actual as <-.
assert(Dest:w2n(ch+n2w(32*j))%w=w2n ch+32*j) by(apply frame_slot_offset;lia).
assert(Cap:n<=2^32) by(pose proof(N.div_le_upper_bound (2^32) width (2^32) ltac:(lia) ltac:(nia));lia).
pose proof(request_list_call_frame s t _ _ _ _ _ hp scratch (ch+n2w(32*j))%w n M H Hi Sc (request_slot_value s j ch Ch) Read Cap
ltac:(pose proof(w2n_lt rq);lia) ltac:(lia) Run) as Frame;split;[|exact Frame].
intros idx stride Sel;destruct(Table idx stride Sel) as(m & V & Small);destruct(request_stride_index idx stride Sel) as(Ix & _).
assert(A:w2n(rq+n2w(16*N.of_nat idx+8))%w=w2n rq+(16*N.of_nat idx+8)) by(apply frame_slot_offset;lia).
exists m;rewrite(Frame (rq+n2w(16*N.of_nat idx+8))%w ltac:(lia) ltac:(right;lia) ltac:(left;lia));auto.
Qed.
End Qz822.

Module Qz823.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Definition request_digest_site p:=invokes_name(strlit "htr_request_list")p || invokes_name(strlit "htr_pcontainer")p.
Example request_digest_writers:forallb(excluded_entry request_digest_site Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma finish_requests_frame {F}(s t:state 64 F) hp out:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(finish_requests,s)=(None,t) ->new_merkle_frame s t hp out.
Proof.
intros M H Fit O Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "out")=Some(ValWord out)) in O;rewrite O in Args;destruct(eval s(loc "ch"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htr_pcontainer")=Some([(strlit "ch",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_htr_pcontainer,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(progressive_container_frame en z hp out 5 rv M H Fit _ _ ltac:(lia) Room Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma request_rows_frame {F} root(start:state 64 F) rq ch out scratch a:
mapped start ->w2n scratch+32<=w2n rq ->w2n rq+80<=w2n ch ->w2n ch+160<=dimword 64 ->w2n out+32<=dimword 64 ->
w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->
(forall p st,reached root start p st ->request_digest_site p=true ->
allocated_through(N.max(w2n a+8)(w2n rq+80))(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)) ->
forall ws k,(forall i width,List.nth_error ws i=Some width ->List.nth_error request_strides(k+i)%nat=Some width) ->
forall s t ret,has_word s(strlit "rq")rq ->has_word s(strlit "ch")ch ->has_word s(strlit "out")out ->bounded_request_table(memory s)rq ->
reached root start(request_hash_rows(N.of_nat k)ws(Seq finish_requests release_return))s ->
evaluate(request_hash_rows(N.of_nat k)ws(Seq finish_requests release_return),s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Scratch Layout Fit Room Old Sep Outside Observe ws;induction ws as[|width ws IH];intros k Sel s t ret R Ch O Table At E.
- destruct(returning_sequence finish_requests _ _ _ _ eq_refl E) as(u & Hash & End);
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl End) as(z & Release & Done).
assert(Here:reached root start finish_requests s) by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Observe _ _ Here eq_refl) as((hp & H & Low & Hi) & Sc).
pose proof(finish_requests_frame s u hp out(path_mapped _ _ _ _ M Here) H Hi O Room Hash a ltac:(lia) Outside) as W.
rewrite(return_zero_state _ _ _ Done);change(memory z a=memory s a);rewrite(release_mark_memory u z (eq_trans(evaluate_code_invariant _ _ _ _ Hash)(path_code _ _ (proj1 M) _ _ Here)) Release);exact W.
- set(row:=request_hash_row(N.of_nat k)width).
destruct(returning_sequence row _ _ _ _ eq_refl E) as(u & Call & Tail).
assert(Here:reached root start row s) by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Observe _ _ Here eq_refl) as((hp & H & Low & Hi) & Sc).
assert(Wid:List.nth_error request_strides k=Some width) by(pose proof(Sel 0%nat width eq_refl) as W;rewrite Nat.add_0_r in W;exact W).
destruct(request_hash_row_frame s u k width hp rq ch scratch Wid (path_mapped _ _ _ _ M Here) H Hi Sc Scratch Ch R Layout ltac:(lia) Fit Table Call) as(Tu & Frame).
pose proof(proj1(discard_done _ _ _ _ Call)) as L.
replace (N.of_nat k+1) with (N.of_nat(S k)) in Tail by lia.
assert(Next:reached root start(request_hash_rows(N.of_nat(S k))ws(Seq finish_requests release_return))u).
{ replace (N.of_nat(S k)) with(N.of_nat k+1) by lia;eapply reached_child;[exact At|apply seq_right_run;exact Call]. }
rewrite(IH (S k) ltac:(intros i w W;replace(S k+i)%nat with(k+S i)%nat by lia;apply Sel;exact W) u t ret
ltac:(unfold has_word;rewrite L;exact R) ltac:(unfold has_word;rewrite L;exact Ch) ltac:(unfold has_word;rewrite L;exact O) Tu Next Tail).
apply(Frame a ltac:(lia) Sep);left;rewrite frame_slot_offset;destruct(request_stride_index k width Wid);lia.
Qed.
End Qz823.

Module Qz824.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz454 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz170 Qz414.
Import alignment.
Import Qz7ea Qz7eb.
Import Qz7ec Qz72f Qz2af Qz35d.
Import Qz7ef.
Import Qz7f3 Qz7f4 Qz7f2.
Import Qz7f5.
Import Qz807.
Lemma allocated_record_locals {F}(s t:state 64 F) key size tail hp bytes ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->bytes<dimword 64 ->
(forall b:state 64 F,eval b size=Some(ValWord(n2w bytes))) ->
evaluate(reserve_hash_record key size tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached(reserve_hash_record key size tail)s tail b /\has_word b key hp /\(forall x w,key<>x ->strlit "mark"<>x ->has_word s x w ->has_word b x w) /\
w2n hp+bytes<=dimword 64 /\memory b=memory s /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small Size E;set(p:=reserve_hash_record key size tail).
destruct(tail_binding_view _ _ _ _ _ p s s t ret (reached_root p s) E) as(vs & pc & ls & sh & val & z & f1 & Args & Look & _ & Mark & _ & At & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(Qz171.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 2)(function_body guestFn_heap_mark) eq_refl (set_locals ls(dec_clock s)) z _ (proj1 M) Mark) as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x) in * end.
assert(C:code c=guest_table) by(exact(path_code p s (proj1 M) _ _ At)).
destruct(tail_binding_view _ _ _ _ _ p s c f1 ret At Body) as(args & pc2 & ls2 & sh2 & r & y & fin & A & L & _ & Call & _ & Here & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite(Size c) in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en y (n2w bytes) r C eq_refl Call) as(base & Ptr & Room & Limit & -> & Mem & _) end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base)) in Ptr;rewrite(f_equal snd Data:globals z=globals s) in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(heap_next hp(n2w bytes))) as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply bind_same|];split.
- intros x w Ne1 Ne2 X;unfold c,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence || exact X.
- split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End Qz824.

Module Qz825.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Theorem installed_requests_frame {F}(s t:state 64 F) hp rq out scratch ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "rq")rq ->has_word s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->
w2n rq+80<=w2n hp ->w2n out+32<=dimword 64 ->bounded_request_table(memory s)rq ->
evaluate(request_hash_program,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Hi R O Sc Scratch Layout Room Table E;rewrite request_hash_shape in E.
destruct(allocated_record_locals s t (strlit "ch") (Panop Mul[panLang.Const(n2w 5);panLang.Const(n2w 32)]) (request_hash_rows 0 request_strides(Seq finish_requests release_return)) hp 160 ret M H Hi ltac:(vm_compute;reflexivity)
ltac:(intro;reflexivity) E) as(b & fin & At & Ch & Vars & Fit & Mem & Tail & End).
rewrite <-request_hash_shape in At;intros a Old Sep Outside.
assert(Floor:allocated_through(N.max(w2n a+8)(w2n rq+80))(globals s)) by(exists hp;split;[exact H|lia]).
assert(Obs:forall p st,reached request_hash_program s p st ->request_digest_site p=true ->
allocated_through(N.max(w2n a+8)(w2n rq+80))(globals st) /\FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ intros p st Path Mark;split.
- refine(runtime_heap_floor request_hash_program s _ (proj1 M) _ request_digest_site request_digest_writers eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) request_hash_program s q y (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
- destruct length_path_checks as(_ & Keys & _);rewrite(proj2(reached_keeps_key _ _ Keys request_hash_program s p st (proj1 M) eq_refl Path));exact Sc. }
rewrite End,(request_rows_frame request_hash_program s rq hp out scratch a M Scratch Layout Fit Room Old Sep Outside Obs request_strides 0%nat
ltac:(intros;assumption) b fin ret (Vars (strlit "rq") rq ltac:(discriminate) ltac:(discriminate) R) Ch (Vars (strlit "out") out ltac:(discriminate) ltac:(discriminate) O)
ltac:(rewrite Mem;exact Table) At Tail),Mem;reflexivity.
Qed.
End Qz825.

Module Qz826.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Lemma requests_call_frame {F}(s t:state 64 F) src dest hp rq out scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s src=Some(ValWord rq) ->eval s dest=Some(ValWord out) ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=w2n rq ->
w2n rq+80<=w2n hp ->w2n out+32<=dimword 64 ->bounded_request_table(memory s)rq ->
evaluate(discard "htr_requests"[src;dest],s)=(None,t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Hi R O Sc Scratch Layout Room Table E;
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite R,O in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_requests")=Some([(strlit "rq",One);(strlit "out",One)],(request_hash_program,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>refine(installed_requests_frame en z hp rq out scratch rv M H Hi _ _ Sc Scratch Layout Room Table Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma bounded_table_transport (m m':word 64->word_lab 64) rq:
bounded_request_table m rq ->(forall off,In off [8;24;40;56;72] ->m'(rq+n2w off)%w=m(rq+n2w off)%w) ->
bounded_request_table m' rq.
Proof.
intros T Cells k width W;destruct(T k width W) as(n & V & Bound);exists n;split;[|exact Bound];rewrite Cells;[exact V|].
destruct k as[|[|[|[|[|k]]]]];try(destruct k;discriminate W);cbn;tauto.
Qed.
Lemma digest_keeps_request_table {F}(s t:state 64 F) hp scratch out rq:
bounded_request_table(memory s)rq ->w2n scratch+32<=w2n rq ->w2n rq+80<=w2n hp ->
(w2n rq+80<=w2n out \/w2n out+32<=w2n rq) ->prior_hash_cell s t hp scratch out ->bounded_request_table(memory t)rq.
Proof.
intros Table Low Hi Outside Frame;apply(bounded_table_transport _ _ _ Table);intros off Row.
assert(Span:off+8<=80) by(destruct Row as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia).
assert(A:w2n(rq+n2w off)%w=w2n rq+off) by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
apply Frame;[lia|right;lia|destruct Outside;[left|right];lia].
Qed.
End Qz826.

Module Qz827.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Definition input_field off:=panLang.Load One(increment(strlit "si")(n2w off)).
Definition hash_chunk off:=increment(strlit "ch")(n2w off).
Definition versioned_hashes_call:=discard "htr_plist_chunks"[input_field 8;input_field 16;input_field 16;hash_chunk 32].
Definition parent_root_copy:=discard "memcpy"[hash_chunk 64;input_field 24;panLang.Const(n2w 32)].
Definition decoded_requests_hash:=discard "htr_requests"[input_field 32;hash_chunk 96].
Definition after_payload_hash:=Seq versioned_hashes_call(Seq parent_root_copy(Seq decoded_requests_hash finish_payload_root)).
Definition payload_field_hash:=discard "htr_payload"[input_field 0;loc "ch"].
Definition full_request_hash:=function_body guestFn_htr_new_payload_request.
Example full_request_hash_shape:full_request_hash=reserve_hash_record(strlit "ch")(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])
(Seq payload_field_hash after_payload_hash).
Proof. reflexivity. Qed.
Lemma returned_field_value {F}(s:state 64 F) si off v w:
has_word s(strlit "si")si ->memory s(si+n2w off)%w=panSem.Word w ->eval s(input_field off)=Some v ->v=ValWord w.
Proof.
intros Si Mem Read;destruct(scalar_load_word _ _ _ Read) as(x & ->);
pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w off) Si) Read) as Cell;rewrite Mem in Cell;injection Cell as <-;reflexivity.
Qed.
Lemma versioned_hashes_frame {F}(s t:state 64 F) si ch hp scratch n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
has_word s(strlit "si")si ->has_word s(strlit "ch")ch ->memory s(si+n2w 16)%w=panSem.Word(n2w n) ->n<=2^32 ->
w2n scratch+32<=dimword 64 ->w2n ch+128<=dimword 64 ->evaluate(versioned_hashes_call,s)=(None,t) ->
prior_hash_cell s t hp scratch (ch+n2w 32)%w.
Proof.
intros M H Hi Sc Si Ch Mem Cap Safe Fit Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & b & ls & rt & rv & z & A & _).
cbn [extra.OPT_MMAP] in A;destruct(eval s(input_field 8)),(eval s(input_field 16)) as[val|] eqn:Read;try discriminate A.
rewrite(returned_field_value s si 16 val _ Si Mem Read) in Read.
exact(chunk_list_call_frame s t _ _ _ _ hp scratch _ n M H Hi Sc (increment_eval _ _ _ (n2w 32) Ch) Read Cap Safe ltac:(rewrite frame_slot_offset;lia) Run).
Qed.
Lemma request_field_hash_frame {F}(s t:state 64 F) si ch hp rq scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
has_word s(strlit "si")si ->has_word s(strlit "ch")ch ->memory s(si+n2w 32)%w=panSem.Word rq ->
w2n scratch+32<=w2n rq ->w2n rq+80<=w2n hp ->w2n ch+128<=dimword 64 ->bounded_request_table(memory s)rq ->
evaluate(decoded_requests_hash,s)=(None,t) ->prior_hash_cell s t hp scratch (ch+n2w 96)%w.
Proof.
intros M H Hi Sc Si Ch Mem Safe Layout Fit Table Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & b & ls & rt & rv & z & A & _).
cbn [extra.OPT_MMAP] in A;destruct(eval s(input_field 32)) as[val|] eqn:Read;[|discriminate A].
rewrite(returned_field_value s si 32 val _ Si Mem Read) in Read.
exact(requests_call_frame s t _ _ hp rq _ scratch M H Hi Read (increment_eval _ _ _ (n2w 96) Ch) Sc Safe Layout ltac:(rewrite frame_slot_offset;lia) Table Run).
Qed.
End Qz827.

Module Qz828.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Definition payload_hash_body:=function_body guestFn_htr_payload.
Definition payload_chunks_body:=match payload_hash_body with Dec _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Fixpoint skip_fields k (p:prog 64):prog 64:=match k,p with S j,Seq _ q=>skip_fields j q|_,_=>p end.
Fixpoint emit_field_prefix ops (tail:prog 64):prog 64:=match ops with []=>tail|op::rest=>Seq(emit_field op)(emit_field_prefix rest tail) end.
Definition payload_static_fields:=quote_fields payload_chunks_body.
Definition payload_extra_stage:=skip_fields 10 payload_chunks_body.
Example payload_static_checked:payload_chunks_body=emit_field_prefix payload_static_fields payload_extra_stage /\
forallb(field_fits 608)payload_static_fields=true /\List.length payload_static_fields=10%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma field_prefix_frame {F} root(start:state 64 F) ch width:
mapped start ->w2n ch+width<=dimword 64 ->
(forall p st,reached root start p st ->fixed_field_mark p=true ->allocated_through(w2n ch)(globals st)) ->
forall ops,forallb(field_fits width)ops=true ->forall tail(s t:state 64 F) ret,has_word s(strlit "ch")ch ->
reached root start(emit_field_prefix ops tail)s ->evaluate(emit_field_prefix ops tail,s)=(Some(panSem.Return ret),t) ->
exists u,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\
forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Fit Obs ops;induction ops as[|op rest IH];intros Good tail s t ret Ch At E.
- exists s;repeat split;auto.
- apply Bool.andb_true_iff in Good as(G & Next);
destruct(returning_sequence (emit_field op) _ _ _ _ ltac:(destruct op;reflexivity) E) as(b & Call & Tail).
assert(Site:reached root start(emit_field op)s) by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Obs _ _ Site (field_observed op)) as(hp & H & Floor & High).
assert(L:locals b=locals s) by(destruct op;exact(proj1(discard_done _ _ _ _ Call))).
destruct(IH Next tail b t ret ltac:(unfold has_word;rewrite L;exact Ch)
ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call]) Tail) as(u & Here & End & Lu & W).
exists u;split;[exact Here|];split;[exact End|];split;[exact(eq_trans Lu L)|].
intros a Old;rewrite(W a Old);exact(field_frame s b hp ch a width op (path_mapped _ _ _ _ M Site) H High ltac:(lia) Ch Fit Old G Call).
Qed.
Theorem payload_static_prefix {F}(start s t:state 64 F) ch ret:
mapped start ->allocated_through(w2n ch)(globals start) ->w2n ch+608<=dimword 64 ->
has_word s(strlit "ch")ch ->reached payload_hash_body start payload_chunks_body s ->evaluate(payload_chunks_body,s)=(Some(panSem.Return ret),t) ->
exists u,reached payload_hash_body start payload_extra_stage u /\evaluate(payload_extra_stage,u)=(Some(panSem.Return ret),t) /\
locals u=locals s /\forall a,w2n a+8<=w2n ch ->memory u a=memory s a.
Proof.
intros M Floor Fit Ch At E;destruct payload_static_checked as(Shape & Fits & _);rewrite Shape in At,E.
refine(field_prefix_frame payload_hash_body start ch 608 M Fit _ payload_static_fields Fits payload_extra_stage s t ret Ch At E).
intros p st Path Mark;refine(runtime_heap_floor payload_hash_body start _ (proj1 M) _ fixed_field_mark field_writers_excluded eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) payload_hash_body start q y (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
End Qz828.

Module Qz829.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7f9 Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7f5 Qz7ee Qz7e9.
Import Qz804 Qz803 Qz802 Qz7fe Qz80f.
Definition mix_bytes:=discard "mix_in_length"[loc "out";loc "n";loc "out"].
Lemma mix_digest_call {F}(s t:state 64 F) src len dst scratch out:code s=guest_table ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->eval s dst=Some(ValWord out) ->
w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(discard "mix_in_length"[src;len;dst],s)=(None,t) ->forall a,
(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C Sc O Fit Room E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O in Args;destruct(eval s src),(eval s len);try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "mix_in_length")=Some([(strlit "root",One);(strlit "len",One);(strlit "out",One)],(function_body guestFn_mix_in_length,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(mix_length_frame en z scratch out rv C Sc _ Fit Room Run) end.
unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition release_mix:=Seq release_payload_mark(Seq mix_bytes(panLang.Return(panLang.Const(n2w 0)))).
Theorem byte_list_hash_frame {F}(s t:state 64 F) hp out scratch n ret:mapped s ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->has_word s(strlit "out")out ->has_word s(strlit "n")(n2w n) ->n<=2^32 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_htr_bytes_list,s)=(Some(panSem.Return ret),t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Fit O Nw Cap Sc Safe Room E;destruct(packed_merge_frame s t (loc "limit_chunks")release_mix hp out n ret M H Fit O Nw Cap Room E)
as(u & fin & Mu & Ou & Nu & Su & W & Tail & End).
destruct(returning_sequence release_payload_mark _ _ _ _ eq_refl Tail) as(z & Rel & R2).
destruct(returning_sequence mix_bytes _ _ _ _ eq_refl R2) as(v & Mix & R).
assert(Oz:has_word z(strlit "out")out) by(unfold has_word;rewrite(proj1(discard_done _ _ _ _ Rel));exact Ou).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ destruct length_path_checks as(_ & Entries & _);exact(eq_trans(run_keeps_key _ _ Entries (release_payload_mark,u)(proj1 Mu) eq_refl _ _ Rel)(eq_trans Su Sc)). }
pose proof(mix_digest_call z v (loc "out")(loc "n")(loc "out") scratch out (eq_trans(evaluate_code_invariant _ _ _ _ Rel)(proj1 Mu)) Sz Oz Safe Room Mix) as MixFrame.
intros a Old S D;rewrite End,(return_zero_state _ _ _ R);change(memory v a=memory s a);rewrite(MixFrame a S D),(release_mark_memory u z (proj1 Mu) Rel);exact(W a Old D).
Qed.
End Qz829.

Module Qz82a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Definition payload_member off:=panLang.Load One(increment(strlit "pl")(n2w off)).
Definition extra_data_call:=discard "htr_bytes_list"[payload_member 16;payload_member 24;panLang.Const(n2w 1);hash_chunk 320].
Definition payload_tx_stage:=skip_fields 3 payload_extra_stage.
Definition payload_block_fields:=quote_fields(skip_fields 1 payload_extra_stage).
Example payload_extra_checked:payload_extra_stage=Seq extra_data_call(emit_field_prefix payload_block_fields payload_tx_stage) /\
forallb(field_fits 608)payload_block_fields=true /\List.length payload_block_fields=2%nat.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition payload_dynamic_site p:=fixed_field_mark p || invokes_name(strlit "htr_bytes_list")p ||
invokes_name(strlit "htr_pbytes")p || invokes_name(strlit "htr_withdrawal")p || invokes_name(strlit "htr_plist_chunks")p ||
invokes_name(strlit "htr_pcontainer")p.
Example payload_dynamic_writers:forallb(excluded_entry payload_dynamic_site Qz3ad.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma payload_heap_at {F}(start:state 64 F) low:mapped start ->allocated_through low(globals start) ->
forall p st,reached payload_hash_body start p st ->payload_dynamic_site p=true ->allocated_through low(globals st).
Proof.
intros M Floor p st Path Mark;refine(runtime_heap_floor payload_hash_body start _ (proj1 M) _ payload_dynamic_site payload_dynamic_writers eq_refl eq_refl Floor p st Path Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) payload_hash_body start q y (proj1 M) eq_refl Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
Qed.
Lemma extra_data_frame {F}(s t:state 64 F) hp ch pl n scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "pl")pl ->has_word s(strlit "ch")ch ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->evaluate(extra_data_call,s)=(None,t) ->prior_hash_cell s t hp scratch (ch+n2w 320)%w.
Proof.
intros M H Hi P Ch Len Cap Sc Safe Fit E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Body & _ & ->).
cbn [extra.OPT_MMAP] in Args;change(hash_chunk 320) with (increment(strlit "ch")(n2w 320)) in Args;rewrite(increment_eval _ _ _ (n2w 320) Ch) in Args;destruct(eval s(payload_member 16)),(eval s(payload_member 24)) as[val|] eqn:Read;try discriminate Args.
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w 24) P) Read) as C;rewrite Len in C;injection C as <-;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htr_bytes_list")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit_chunks",One);(strlit "out",One)],(function_body guestFn_htr_bytes_list,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>refine(byte_list_hash_frame en z hp (ch+n2w 320)%w scratch n rv M H Hi _ _ Cap Sc Safe ltac:(rewrite frame_slot_offset;lia) Body) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem payload_extra_prefix {F}(start s t:state 64 F) ch pl scratch n ret:
mapped start ->allocated_through(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->w2n ch+608<=dimword 64 ->has_word s(strlit "ch")ch ->has_word s(strlit "pl")pl ->
memory s(pl+n2w 24)%w=panSem.Word(n2w n) ->n<=2^32 ->reached payload_hash_body start payload_extra_stage s ->
evaluate(payload_extra_stage,s)=(Some(panSem.Return ret),t) ->
exists u,reached payload_hash_body start payload_tx_stage u /\evaluate(payload_tx_stage,u)=(Some(panSem.Return ret),t) /\locals u=locals s /\
forall a,w2n a+8<=w2n ch ->(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory u a=memory s a.
Proof.
intros M Floor Sc Safe Fit Ch P Len Bound At E;destruct payload_extra_checked as(Shape & Good & _);rewrite Shape in At,E.
destruct(returning_sequence extra_data_call _ _ _ _ eq_refl E) as(z & Call & End).
assert(Here:reached payload_hash_body start extra_data_call s) by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(payload_heap_at start _ M Floor) as Obs;destruct(Obs _ _ Here eq_refl) as(hp & H & Low & Hi).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(reached_keeps_key _ _ Keys payload_hash_body start _ _ (proj1 M) eq_refl Here)) as Key.
pose proof(extra_data_frame s z hp ch pl n scratch (path_mapped _ _ _ _ M Here) H Hi P Ch Len Bound (eq_trans Key Sc) Safe Fit Call) as W.
pose proof(proj1(discard_done _ _ _ _ Call)) as L.
destruct(field_prefix_frame payload_hash_body start ch 608 M Fit ltac:(intros p st Path Mark;apply(Obs _ _ Path);unfold payload_dynamic_site;rewrite Mark;reflexivity)
payload_block_fields Good payload_tx_stage z t ret ltac:(unfold has_word;rewrite L;exact Ch) ltac:(eapply reached_child;[exact At|apply seq_right_run;exact Call]) End)
as(u & Next & Body & Lu & Rest);exists u;split;[exact Next|];split;[exact Body|];split;[exact(eq_trans Lu L)|].
intros a Old Sep;rewrite(Rest a Old);apply(W a ltac:(lia) Sep);left;rewrite frame_slot_offset;lia.
Qed.
End Qz82a.

Module Qz82b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Inductive payload_list:=Transactions|Withdrawals.
Definition payload_count_name which:=match which with Transactions=>"ntx"|Withdrawals=>"nwd" end.
Definition payload_count_guard key:exp 64:=Cmp Less(loc "i")(loc key).
Definition tx_address:exp 64:=indexed_address(strlit "txs")(strlit "i")16.
Definition tx_len_addr:exp 64:=Op Add[loc "txs";Panop Mul[loc "i";panLang.Const(n2w 16)];panLang.Const(n2w 8)].
Definition payload_item_call which:=match which with
|Transactions=>discard "htr_pbytes"[panLang.Load One tx_address;panLang.Load One tx_len_addr;request_destination]
|Withdrawals=>discard "htr_withdrawal"[indexed_address(strlit "wd")(strlit "i")44;request_destination] end.
Definition payload_item which:=Seq(payload_item_call which)request_increment.
Definition payload_items_loop which:=While(payload_count_guard(payload_count_name which))(payload_item which).
Fixpoint find_count_loop key(p:prog 64):option(prog 64):=match p with
|While (Cmp Less _ (Var Local n)) _=>if bool_decide(n=strlit key) then Some p else None
|Dec _ _ _ q|DecCall _ _ _ _ q=>find_count_loop key q
|Seq l r=>match find_count_loop key l with Some q=>Some q|None=>find_count_loop key r end
|_=>None end.


Lemma payload_guard_bound {F}(s:state 64 F) key j n w:j<=n ->n<=2^32 ->
has_word s(strlit "i")(n2w j) ->has_word s(strlit key)(n2w n) ->eval s (payload_count_guard key)=Some(ValWord w) ->w<>n2w 0 ->j<n.
Proof.
intros Le Cap I N;cbn [payload_count_guard loc eval];rewrite I,N;cbn [asm.word_cmp ValWord];rewrite word_lt_Zs.
destruct(Z.ltb_spec (Zs(n2w j:word 64))(Zs(n2w n:word 64)));intros [= <-] NZ;[|contradiction].
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold signed_index in *;
change(INT_MIN 64) with 9223372036854775808 in *;change(2^32) with 4294967296 in Cap;
rewrite !w2n_n2w in *;change(dimword 64) with 18446744073709551616 in *;
repeat rewrite N.mod_small in * by lia;lia.
Qed.
End Qz82b.

Module Qz82c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Definition prior_payload_cells {F}(s t:state 64 F)(roots scratch:word 64):=forall a,w2n a+8<=w2n roots ->
(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->memory t a=memory s a.
Definition tx_length_cell (txs:word 64) j:=(txs+n2w(16*j+8))%w.
Definition tx_lengths (mem:word 64->word_lab 64) txs n:=forall j,j<n ->exists bytes,bytes<=2^32 /\mem(tx_length_cell txs j)=panSem.Word(n2w bytes).
Lemma tx_len_address {F}(s:state 64 F) txs j:has_word s(strlit "txs")txs ->has_word s(strlit "i")(n2w j) ->
eval s tx_len_addr=Some(ValWord(tx_length_cell txs j)).
Proof.
intros T I;cbn [tx_len_addr loc eval extra.OPT_MMAP];rewrite T,I;
change(Some(ValWord(txs+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord(tx_length_cell txs j))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;unfold tx_length_cell;rewrite N.mul_comm;reflexivity.
Qed.
Lemma pbytes_call_frame {F}(s t:state 64 F) src len dest hp out n scratch:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->eval s dest=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->
n<=2^32 ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->
w2n out+32<=dimword 64 ->evaluate(discard "htr_pbytes"[src;len;dest],s)=(None,t) ->prior_hash_cell s t hp scratch out.
Proof.
intros M H Hi O Nw Cap Sc Safe Fit E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & rt & rv & z & Args & L & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite O,Nw in Args;destruct(eval s src);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_htr_pbytes,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(progressive_bytes_frame en z hp scratch out n rv M H Hi _ _ Cap Sc Safe Fit Run) end.
all:unfold has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma payload_item_frame {F} which(s t:state 64 F) roots hp scratch j n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n roots<=w2n hp ->
has_word s(strlit "roots")roots ->has_word s(strlit "i")(n2w j) ->j<n ->w2n roots+32*n<=dimword 64 ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->
(which=Transactions ->exists txs,has_word s(strlit "txs")txs /\tx_lengths(memory s)txs n) ->
evaluate(payload_item_call which,s)=(None,t) ->prior_payload_cells s t roots scratch.
Proof.
intros M H Hi Base R I Less Room Sc Safe Tx Run;set(dest:=indexed_word roots(n2w j)32).
assert(D:w2n dest=w2n roots+32*j).
{ unfold dest,indexed_word;rewrite word_mul_n2w,frame_slot_offset by lia;lia. }
assert(De:eval s request_destination=Some(ValWord dest)) by(exact(indexed_eval _ _ _ _ _ _ R I)).
intros a Old Sep;destruct which.
- destruct(Tx eq_refl) as(txs & T & Lengths);destruct(Lengths j Less) as(bytes & Bound & Cell).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & rv & z & Args & _).
cbn [extra.OPT_MMAP] in Args;destruct(eval s(panLang.Load One tx_address)),(eval s(panLang.Load One tx_len_addr)) as[val|] eqn:Read;try discriminate Args.
destruct(scalar_load_word _ _ _ Read) as(w & ->);pose proof(read_cell_word _ _ _ _ (tx_len_address s txs j T I) Read) as A;rewrite Cell in A;injection A as <-.
apply(pbytes_call_frame s t _ _ _ hp dest bytes scratch M H Hi De Read Bound Sc Safe ltac:(lia) Run a ltac:(lia) Sep);left;lia.
- apply(installed_record_call s t "htr_withdrawal" _ _ hp dest ltac:(left;reflexivity) M H Hi De ltac:(lia) Run a ltac:(lia));left;lia.
Qed.
End Qz82c.

Module Qz82d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Definition tx_loop_inputs {F} which(s:state 64 F) (roots scratch:word 64) n:=which=Transactions ->
exists txs,has_word s(strlit "txs")txs /\w2n scratch+32<=w2n txs /\w2n txs+16*n<=w2n roots /\tx_lengths(memory s)txs n.
Lemma tx_lengths_preserved {F}(s t:state 64 F) roots scratch n txs:
w2n scratch+32<=w2n txs ->w2n txs+16*n<=w2n roots ->tx_lengths(memory s)txs n ->
prior_payload_cells s t roots scratch ->tx_lengths(memory t)txs n.
Proof.
intros Low High Sizes Frame j Less;destruct(Sizes j Less) as(bytes & Cap & Cell).
assert(A:w2n(tx_length_cell txs j)=w2n txs+(16*j+8)) by(unfold tx_length_cell;apply frame_slot_offset;pose proof(w2n_lt roots);lia).
exists bytes;split;[exact Cap|rewrite(Frame (tx_length_cell txs j) ltac:(lia) ltac:(right;lia));exact Cell].
Qed.
Theorem payload_loop_preserves {F} which(s t:state 64 F) roots scratch n:
mapped s ->allocated_through(w2n roots)(globals s) ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
w2n scratch+32<=dimword 64 ->n<=2^32 ->w2n roots+32*n<=dimword 64 ->
has_word s(strlit "roots")roots ->has_word s(strlit(payload_count_name which))(n2w n) ->has_word s(strlit "i")(n2w 0) ->
tx_loop_inputs which s roots scratch n ->evaluate(payload_items_loop which,s)=(None,t) ->prior_payload_cells s t roots scratch.
Proof.
intros M Floor Sc Safe Cap Room R Nw I Tx Run;set(loop:=payload_items_loop which).
assert(Obs:forall st,reached loop s (payload_item_call which)st ->allocated_through(w2n roots)(globals st) /\
FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch)).
{ intros st Path;split.
- refine(runtime_heap_floor loop s _ (proj1 M) _ payload_dynamic_site payload_dynamic_writers ltac:(destruct which;reflexivity)
ltac:(destruct which;reflexivity) Floor _ st Path ltac:(destruct which;reflexivity)).
intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) loop s q y (proj1 M) ltac:(destruct which;reflexivity) Visit) as Q.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Q.
- destruct length_path_checks as(_ & Entries & _);rewrite(proj2(reached_keeps_key _ _ Entries loop s _ _ (proj1 M) ltac:(destruct which;reflexivity) Path));exact Sc. }
assert(A:forall fuel st j,clock st=fuel ->reached loop s loop st ->j<=n ->
has_word st(strlit "roots")roots ->has_word st(strlit(payload_count_name which))(n2w n) ->has_word st(strlit "i")(n2w j) ->
tx_loop_inputs which st roots scratch n ->evaluate(loop,st)=(None,t) ->prior_payload_cells st t roots scratch).
{ induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0);intros st j <- Site Le Rs Ns Is Ts E.
set(g:=payload_count_guard(payload_count_name which));set(body:=payload_item which);
change(evaluate(While g body,st)=(None,t)) in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st g) as[[[w]| | ]|] eqn:G;try discriminate E;destruct(negb _) eqn:On;[|injection E as <-;intros a Old Sep;reflexivity].
assert(Nz:w<>n2w 0) by(intro Eq;subst;discriminate On).
destruct(clock st=?0) eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
destruct(evaluate(body,dec_clock st)) as[[r|]z] eqn:Step in E.
- pose proof(byte_flow_sound body ltac:(destruct which;reflexivity) _ _ _ Step) as Q;destruct r;try discriminate;contradiction.
- pose proof(payload_guard_bound st _ j n w Le Cap Is Ns G Nz) as Less.
destruct(seq_done _ _ _ _ Step) as(u & Call & Increment).
assert(Here:reached loop s(payload_item_call which)(dec_clock st)) by(eapply reached_child;[eapply reached_child;[exact Site|apply(while_body_run g body st w G Nz Time)]|apply seq_left_run]).
destruct(Obs _ Here) as((hp & H & Low & High) & Scratch).
pose proof(payload_item_frame which(dec_clock st)u roots hp scratch j n (path_mapped _ _ _ _ M Here) H High Low Rs Is Less Room Scratch Safe
ltac:(intro T;destruct(Ts T) as(ts & K & _ & _ & Sizes);exists ts;exact(conj K Sizes)) Call) as Frame.
destruct(assignment_state _ _ _ _ Increment) as(x & V & Z);assert(Fz:prior_payload_cells st z roots scratch) by(rewrite Z;exact Frame).
pose proof(nested_stride_sound(strlit "i")body 1 ltac:(destruct which;reflexivity) (dec_clock st)(n2w j) Is) as Inc.
pose proof(nested_stride_sound(strlit(payload_count_name which))body 0 ltac:(destruct which;reflexivity) (dec_clock st)(n2w n) Ns) as Count.
pose proof(nested_stride_sound(strlit "roots")body 0 ltac:(destruct which;reflexivity) (dec_clock st)roots Rs) as Roots.
rewrite Step,word_add_n2w in Inc;rewrite Step,(proj1 WORD_ADD_0) in Count,Roots.
assert(Tz:tx_loop_inputs which z roots scratch n).
{ intro T;destruct(Ts T) as(ts & K & Lo & Hi & Sizes);exists ts;split.
- pose proof(nested_stride_sound(strlit "txs")body 0 ltac:(destruct which;reflexivity) (dec_clock st)ts K) as B;rewrite Step,(proj1 WORD_ADD_0) in B;exact B.
- split;[exact Lo|split;[exact Hi|exact(tx_lengths_preserved st z roots scratch n ts Lo Hi Sizes Fz)]]. }
assert(Back:reached loop s loop z) by(eapply reached_child;[exact Site|apply(while_next_run g body st w None z G Nz Time Step (or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step) as Spent;change(clock z<=clock st-1) in Spent.
pose proof(IH(clock z) ltac:(lia) z (j+1) eq_refl Back ltac:(lia) Roots Count Inc Tz E) as Tail.
intros a Old Sep;exact(eq_trans(Tail a Old Sep)(Fz a Old Sep)). }
exact(A(clock s)s 0 eq_refl (reached_root _ _) ltac:(lia) R Nw I Tx Run).
Qed.
End Qz82d.

Module Qz82e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz454 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz170 Qz414.
Import alignment.
Import Qz7ea Qz7eb.
Import Qz7ec Qz72f Qz2af Qz35d.
Import Qz7ef.
Import Qz7f3 Qz7f4 Qz7f2.
Import Qz7f5.
Lemma reached_payload_allocation {F}root(start s t:state 64 F) key e tail n hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->
reached root start(DecCall key One(strlit "alloc")[e]tail)s ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached root start tail b /\mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
heap_ptr_at b(heap_next hp(n2w n)) /\w2n hp+n<=w2n(heap_next hp(n2w n)) /\w2n(heap_next hp(n2w n))<=w2n heap_limit /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small V At E;destruct(tail_binding_view _ _ _ _ _ root start s t ret At E) as(vs & pc & ls & sh & val & z & fin & Args & Look & _ & Call & _ & Here & Body & ->).
cbn [extra.OPT_MMAP] in Args;rewrite V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w n) val (proj1 M) eq_refl Call) as(p & Hp & Room & Limit & -> & Mem & Gl) end.
change(heap_ptr_at s p) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end;split;[exact Here|].
split;[exact(mapped_preserved _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body eq_refl))).
Qed.
Lemma reached_payload_mark {F}root(start s t:state 64 F) key tail hp ret:
mapped s ->heap_ptr_at s hp ->reached root start(DecCall key One(strlit "heap_mark")[]tail)s ->evaluate(DecCall(key)One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),reached root start tail b /\mapped b /\locals b=locals s |+(key,ValWord hp) /\memory_globals b=memory_globals s /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H At E;destruct(tail_binding_view _ _ _ _ _ root start s t ret At E) as(vs & pc & ls & sh & val & z & fin & Args & Look & _ & Call & _ & Here & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(Qz171.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(mapped_preserved _ _ _ _ Call M) as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z)) in Call.
rewrite evaluate_eqn in Call;cbn [evaluate_body eval set_locals dec_clock set_clock globals] in Call;unfold heap_ptr_at in H;rewrite H in Call.
destruct(_<=?_) in Call;[injection Call as <- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|reflexivity].
Qed.
End Qz82e.

Module Qz82f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Definition roots_size key:exp 64:=Op Add[Panop Mul[loc key;panLang.Const(n2w 32)];panLang.Const(n2w 32)].
Definition tx_after_loop:=match payload_tx_stage with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq _ q)))))=>q|_=>panLang.Skip end.
Definition tx_loop_stage:=Seq(payload_items_loop Transactions)tx_after_loop.
Definition tx_index_stage:=Dec(strlit "i")One(panLang.Const(n2w 0))tx_loop_stage.
Definition tx_allocate_stage:=DecCall(strlit "roots")One(strlit "alloc")[roots_size "ntx"]tx_index_stage.
Definition tx_mark_stage:=DecCall(strlit "m2")One(strlit "heap_mark")[]tx_allocate_stage.
Example installed_tx_stage:payload_tx_stage=Dec(strlit "txs")One(payload_member 32)(Dec(strlit "ntx")One(payload_member 40)tx_mark_stage).
Proof. reflexivity. Qed.
Lemma roots_size_value {F}(s:state 64 F) key n:has_word s(strlit key)(n2w n) ->eval s(roots_size key)=Some(ValWord(n2w(n*32+32))).
Proof. intro N;cbn [roots_size loc eval extra.OPT_MMAP];rewrite N;
change(Some(ValWord(((n2w n*n2w 32)+(n2w 32+n2w 0))%w:word 64))=Some(ValWord(n2w(n*32+32)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. Qed.
Lemma payload_member_read {F}(s:state 64 F) pl off w v:has_word s(strlit "pl")pl ->memory s(pl+n2w off)%w=panSem.Word w ->
eval s(payload_member off)=Some v ->v=ValWord w.
Proof. intros P M Read;destruct(scalar_load_word _ _ _ Read) as(x & ->);pose proof(read_cell_word _ _ _ _ (increment_eval _ _ _ (n2w off) P) Read) as Cell;
rewrite M in Cell;injection Cell as <-;reflexivity. Qed.
Lemma tx_arrays_bound {F} root(start s t:state 64 F) pl txs n ret:
reached root start payload_tx_stage s ->has_word s(strlit "pl")pl ->
memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->
evaluate(payload_tx_stage,s)=(Some(panSem.Return ret),t) ->
exists b fin,reached root start tx_mark_stage b /\evaluate(tx_mark_stage,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
memory_globals b=memory_globals s /\has_word b(strlit "txs")txs /\has_word b(strlit "ntx")(n2w n) /\
(forall k w,k<>strlit "txs" ->k<>strlit "ntx" ->has_word s k w ->has_word b k w).
Proof.
intros Site P Tx N E;rewrite installed_tx_stage in Site,E;
destruct(declared_return_view _ _ _ _ root start s t ret Site E) as(v & z & Read & Here & Tail & End).
rewrite(payload_member_read s pl 32 txs v P Tx Read) in *.
set(c:=set_var(strlit "txs")(ValWord txs)s) in *.
assert(Pc:has_word c(strlit "pl")pl) by(apply bind_other;[discriminate|exact P]).
destruct(declared_return_view _ _ _ _ root start c z ret Here Tail) as(v2 & fin & Read2 & Inside & Body & End2);
rewrite(payload_member_read c pl 40 (n2w n) v2 Pc N Read2) in *.
eexists;exists fin;split;[exact Inside|];split;[exact Body|];split;[exact(eq_trans End End2)|];split;[reflexivity|].
split;[apply bind_other;[discriminate|apply bind_same]|];split;[apply bind_same|].
intros k w A B H;apply bind_other;[congruence|apply bind_other;congruence].
Qed.
End Qz82f.

Module Qz830.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Theorem payload_tx_iteration_frame {F}(start s t:state 64 F) hp scratch txs n ret:
mapped start ->reached payload_hash_body start tx_mark_stage s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->(0<n ->w2n scratch+32<=w2n txs) ->w2n txs+16*n<=w2n hp ->
has_word s(strlit "txs")txs ->has_word s(strlit "ntx")(n2w n) ->tx_lengths(memory s)txs n ->n<=2^32 ->
evaluate(tx_mark_stage,s)=(Some(panSem.Return ret),t) ->
exists u fin,reached payload_hash_body start tx_after_loop u /\evaluate(tx_after_loop,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
has_word u(strlit "roots")hp /\has_word u(strlit "ntx")(n2w n) /\has_word u(strlit "m2")hp /\w2n hp+32*n+32<=dimword 64 /\
(forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->has_word s k w ->has_word u k w) /\prior_payload_cells s u hp scratch.
Proof.
intros M Site H Hi Sc Safe Low Gap Tx Nw Sizes Cap E.
destruct(reached_payload_mark payload_hash_body start s t (strlit "m2") tx_allocate_stage hp ret (path_mapped _ _ _ _ M Site) H Site E)
as(b & z & At & Mb & Lb & Db & Alloc & End).
assert(Hb:heap_ptr_at b hp) by(unfold heap_ptr_at;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:has_word b(strlit "ntx")(n2w n)) by(unfold has_word;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(reached_payload_allocation payload_hash_body start b z (strlit "roots")(roots_size "ntx")tx_index_stage (n*32+32) hp ret Mb Hb Hi
ltac:(change(dimword 64) with 18446744073709551616;change(2^32) with 4294967296 in Cap;lia) (roots_size_value b "ntx" n Nb) At Alloc)
as(c & z2 & AtC & Mc & Lc & Mem & Next & Room & Limit & Index & End2).
destruct(declared_return_view _ _ _ _ payload_hash_body start c z2 ret AtC Index) as(v & fin & Zero & Inside & Body & End3);injection Zero as <-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c) in *.
destruct(Qz8f.seq_return_after (payload_items_loop Transactions) tx_after_loop en fin ret (fun x y v X=>byte_flow_sound (payload_items_loop Transactions) eq_refl x y _ X) Body) as(u & Loop & Tail).
assert(Here:reached payload_hash_body start(payload_items_loop Transactions)en) by(eapply reached_child;[exact Inside|apply seq_left_run]).
assert(Back:reached payload_hash_body start tx_after_loop u) by(eapply reached_child;[exact Inside|apply seq_right_run;exact Loop]).
assert(R:has_word en(strlit "roots")hp) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite Lc,!FLOOKUP_UPDATE;reflexivity).
assert(Mark:has_word en(strlit "m2")hp) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;reflexivity).
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->has_word s k w ->has_word en k w).
{ intros k w Rk Mk Ik V;unfold en,has_word;cbn [set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence || exact V. }
assert(Ne:has_word en(strlit "ntx")(n2w n)) by(apply Kept;congruence || discriminate).
assert(Me:memory en=memory s) by(exact(eq_trans Mem(f_equal fst Db))).
assert(Floor:allocated_through(w2n hp)(globals en)) by(exists(heap_next hp(n2w(n*32+32)));split;[exact Next|lia]).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(reached_keeps_key _ _ Keys payload_hash_body start _ _ (proj1 M) eq_refl Here)) as Key.
pose proof(w2n_lt(heap_next hp(n2w(n*32+32)))) as Dim.
assert(Frame:prior_payload_cells en u hp scratch).
{ destruct(N.eq_dec n 0) as[Empty|Pos].
- rewrite Empty in Ne;pose proof Loop as ZeroLoop;unfold payload_items_loop in ZeroLoop;rewrite evaluate_eqn in ZeroLoop;cbn [evaluate_body] in ZeroLoop.
assert(I0:has_word en(strlit "i")(n2w 0)) by apply bind_same.
cbn [payload_count_guard payload_count_name loc eval] in ZeroLoop;rewrite I0,Ne in ZeroLoop;
injection ZeroLoop as <-;intros a Old Sep;reflexivity.
- specialize(Low ltac:(lia));exact(payload_loop_preserves Transactions en u hp scratch n Mc Floor (eq_trans Key Sc) ltac:(lia) Cap ltac:(lia) R Ne (bind_same _ _ _)
ltac:(intros _;exists txs;split;[apply Kept;congruence || discriminate|rewrite Me;auto]) Loop). }
assert(Save:forall k w,k<>strlit "i" ->has_word en k w ->has_word u k w).
{ intros k w Diff V;assert(Check:nested_stride k(payload_items_loop Transactions)=Some 0).
{ cbn [payload_items_loop payload_item payload_item_call request_increment nested_stride break_free counter_effect];destruct(decide _);congruence || reflexivity. }
pose proof(nested_stride_sound k _ 0 Check en w V) as B;rewrite Loop,(proj1 WORD_ADD_0) in B;exact B. }
exists u,fin;split;[exact Back|];split;[exact Tail|];split;[exact(eq_trans End(eq_trans End2 End3))|].
split;[apply Save;[discriminate|exact R]|];split;[apply Save;[discriminate|exact Ne]|];split;[apply Save;[discriminate|exact Mark]|];split;[lia|].
split;[intros k w Kr Km Ki V;apply Save;[exact Ki|exact(Kept k w Kr Km Ki V)]|intros a Old Sep;rewrite(Frame a Old Sep),Me;reflexivity].
Qed.
End Qz830.

Module Qz831.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Import Qz830.
Definition hash_item_roots which:=discard "htr_plist_chunks"[loc "roots";loc(payload_count_name which);loc(payload_count_name which);
hash_chunk(match which with Transactions=>416|Withdrawals=>448 end)].
Definition release_item_roots:=discard "heap_release"[loc "m2"].
Definition withdraw_stage:=skip_fields 2 tx_after_loop.
Example installed_tx_finish:tx_after_loop=Seq(hash_item_roots Transactions)(Seq release_item_roots withdraw_stage).
Proof. reflexivity. Qed.
Lemma release_item_state {F}(s t:state 64 F) mark:code s=guest_table ->has_word s(strlit "m2")mark ->
evaluate(release_item_roots,s)=(None,t) ->memory t=memory s /\heap_ptr_at t mark.
Proof.
intros C Mark E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "m2")=Some(ValWord mark)) in Mark;rewrite Mark in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(returning_sequence (Assign Global(strlit "heap_ptr")(loc "m")) _ _ _ _ eq_refl Run) as(u & Store & Ret).
rewrite(return_zero_state _ _ _ Ret);rewrite evaluate_eqn in Store;cbn [evaluate_body eval loc set_locals locals ZIP MAP List.map] in Store;rewrite FLOOKUP_FUPDATE_LIST in Store.
change(ALOOKUP (REVERSE [(strlit "m",ValWord mark)]) (strlit "m")) with (Some(ValWord mark)) in Store;cbn iota in Store.
destruct(is_valid_value _ _ _ _) in Store;[injection Store as <-|discriminate];split;[reflexivity|change(FLOOKUP(globals s |+(strlit "heap_ptr",ValWord mark))(strlit "heap_ptr")=Some(ValWord mark));rewrite FLOOKUP_UPDATE;reflexivity].
Qed.
Lemma payload_list_finish {F} which(start s t:state 64 F) ch scratch n mark ret tail:
mapped start ->allocated_through(w2n ch)(globals start) ->FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->
reached payload_hash_body start (Seq(hash_item_roots which)(Seq release_item_roots tail))s ->has_word s(strlit "ch")ch ->
has_word s(strlit "m2")mark ->has_word s(strlit(payload_count_name which))(n2w n) ->n<=2^32 ->
w2n ch+608<=dimword 64 ->w2n scratch+32<=dimword 64 ->
evaluate(Seq(hash_item_roots which)(Seq release_item_roots tail),s)=(Some(panSem.Return ret),t) ->
exists u,reached payload_hash_body start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),t) /\
heap_ptr_at u mark /\locals u=locals s /\prior_payload_cells s u ch scratch.
Proof.
intros M Floor Sc At Ch Mark Nw Cap Fit Safe E;
destruct(returning_sequence (hash_item_roots which) _ _ _ _ eq_refl E) as(b & Call & End).
destruct(returning_sequence release_item_roots _ _ _ _ eq_refl End) as(u & Rel & Body).
assert(Here:reached payload_hash_body start(hash_item_roots which)s) by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Next:reached payload_hash_body start tail u) by(eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Call]|apply seq_right_run;exact Rel]).
destruct(payload_heap_at start _ M Floor _ _ Here ltac:(destruct which;reflexivity)) as(hp & H & Low & Hi);destruct length_path_checks as(_ & Keys & _);
pose proof(proj2(reached_keeps_key _ _ Keys payload_hash_body start _ _ (proj1 M) eq_refl Here)) as Key.
set(off:=match which with Transactions=>416|Withdrawals=>448 end).
assert(O:off+32<=608) by(destruct which;vm_compute;discriminate || congruence).
assert(D:w2n(ch+n2w off)%w=w2n ch+off) by(apply frame_slot_offset;lia).
pose proof(chunk_list_call_frame s b (loc "roots")(loc(payload_count_name which))(loc(payload_count_name which))(hash_chunk off) hp scratch (ch+n2w off)%w n (path_mapped _ _ _ _ M Here) H Hi (eq_trans Key Sc) (increment_eval _ _ _ (n2w off) Ch) Nw Cap Safe ltac:(lia) Call) as W.
pose proof(proj1(discard_done _ _ _ _ Call)) as L;destruct(release_item_state b u mark (eq_trans(evaluate_code_invariant _ _ _ _ Call)(path_code _ _ (proj1 M) _ _ Here)) ltac:(unfold has_word;rewrite L;exact Mark) Rel) as(Mem & Hp).
exists u;split;[exact Next|];split;[exact Body|];split;[exact Hp|];split;[exact(eq_trans(proj1(discard_done _ _ _ _ Rel))L)|].
intros a Old Sep;rewrite Mem;apply(W a ltac:(lia) Sep);left;lia.
Qed.
End Qz831.

Module Qz832.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Import Qz830.
Import Qz831.
Definition tx_binding_site(p:prog 64):=match p with Dec k _ _ (Dec k2 _ _ _)=>bool_decide(k=strlit "txs") && bool_decide(k2=strlit "ntx")|_=>false end.
Example tx_binding_writers:forallb(excluded_entry tx_binding_site Qz3ad.writer_family)(functions guestAst)=true.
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
End Qz832.

Module Qz833.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Import Qz830.
Import Qz831.
Import Qz832.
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
End Qz833.

Module Qz834.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Import Qz830.
Import Qz831.
Import Qz832.
Import Qz833.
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
destruct(Qz8f.seq_return_after (payload_items_loop Withdrawals) _ _ _ _ (fun x y v X=>byte_flow_sound (payload_items_loop Withdrawals) eq_refl x y _ X) Part2) as(f & Loop & After).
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
End Qz834.

Module Qz835.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Import Qz830.
Import Qz831.
Import Qz832.
Import Qz833.
Import Qz834.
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
End Qz835.

Module Qz836.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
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
assert(At:reached payload_hash_body s payload_chunks_body c) by(exact(Qze3.reached_trans _ _ _ _ _ _ Site Here)).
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
End Qz836.

Module Qz837.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Import Qz830.
Import Qz831.
Import Qz832.
Import Qz833.
Import Qz834.
Import Qz835 Qz836.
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
End Qz837.

Module Qz838.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Definition payload_digest_site p:=invokes_name(strlit "htr_plist_chunks")p || invokes_name(strlit "htr_requests")p || merkle_site p.
Example payload_digest_writers:forallb(excluded_entry payload_digest_site Qz3ad.writer_family)(functions guestAst)=true.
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
pose proof(Qz414.copy_call_range u b (hash_chunk 64)(input_field 24)(panLang.Const(n2w 32)) (ch+n2w 64)%w 32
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
End Qz838.

Module Qz839.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Import Qz830.
Import Qz831.
Import Qz832.
Import Qz833.
Import Qz834.
Import Qz835 Qz836.
Import Qz837 Qz838.
Import Qz9e Qz78c Qz78b.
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
End Qz839.

Module Qz83a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Import Qz830.
Import Qz831.
Import Qz832.
Import Qz833.
Import Qz834.
Import Qz835 Qz836.
Import Qz837 Qz838.
Import Qz9e Qz78c Qz78b.
Import Qz839.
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
assert(Kept:forall key w,Qz42.framed key if_previous=true ->has_word b key w ->has_word z key w)
by(intros key w Test V;unfold has_word;rewrite(Qz42.framed_sound _ _ Test _ _ _ Maybe Logic.I);exact V).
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
End Qz83a.

Module Qz83b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Import Qz830.
Import Qz831.
Import Qz832.
Import Qz833.
Import Qz834.
Import Qz835 Qz836.
Import Qz837 Qz838.
Import Qz9e Qz78c Qz78b.
Import Qz839.
Import Qz83a.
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
assert(K:forall key w,Qz42.framed key split_row=true ->has_word s key w ->has_word u key w)
by(intros key w Good V;unfold has_word;rewrite(Qz42.framed_sound _ _ Good _ _ _ Row Logic.I);exact V).
pose proof(nested_stride_sound(strlit "i")split_row 1 eq_refl (dec_clock s)(n2w j) I) as Inc;rewrite Row,word_add_n2w in Inc.
exact(IH(clock u) ltac:(lia) u eq_refl t (j+1) last (eq_trans(evaluate_code_invariant _ _ _ _ Row) C)
(K (strlit "arr") _ eq_refl A)(K (strlit "p") _ eq_refl P)(K (strlit "len") _ eq_refl L)(K (strlit "first") _ eq_refl Fst)(K (strlit "count") _ eq_refl Count) Inc Prev ltac:(lia) Small Cap Fit
(fun _=>Last) ltac:(replace(j+1-1) with j by lia;exact Sizes) E).
Qed.
End Qz83b.

Module Qz83c.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Import Qz830.
Import Qz831.
Import Qz832.
Import Qz833.
Import Qz834.
Import Qz835 Qz836.
Import Qz837 Qz838.
Import Qz9e Qz78c Qz78b.
Import Qz839.
Import Qz83a.
Import Qz83b Qz78e.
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
destruct(Qz8f.seq_return_after (While split_loop_test split_row) _ _ _ _ (fun st fin r X=>byte_flow_sound (While split_loop_test split_row) eq_refl st fin _ X) Body) as(u & Loop & Tail).
assert(Ib:has_word b(strlit "i")(n2w 0)) by(apply bind_other;[discriminate|apply bind_same]).
assert(Ab:has_word b(strlit "arr")arr) by(apply K;congruence || discriminate).
assert(Lb:has_word b(strlit "len")len) by(apply K;congruence || discriminate).
assert(Nb:has_word b(strlit "count")(n2w n)) by(apply K;congruence || discriminate).
destruct(split_loop_lengths arr p len first n b u 0 first C Ab (K (strlit "p") _ ltac:(discriminate) ltac:(discriminate) P)
Lb (K (strlit "first") _ ltac:(discriminate) ltac:(discriminate) Fst) Nb Ib ltac:(apply bind_same)
ltac:(lia) Small Cap Fit ltac:(lia) ltac:(intros j B;lia) Loop) as(Sizes & last & Prev & Bound).
assert(Ku:forall key w,Qz42.framed key(While split_loop_test split_row)=true ->has_word b key w ->has_word u key w)
by(intros key w Good H;unfold has_word;rewrite(Qz42.framed_sound _ _ Good _ _ _ Loop Logic.I);exact H).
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
End Qz83c.

Module Qz83d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Import Qz830.
Import Qz831.
Import Qz832.
Import Qz833.
Import Qz834.
Import Qz835 Qz836.
Import Qz837 Qz838.
Import Qz9e Qz78c Qz78b.
Import Qz839.
Import Qz83a.
Import Qz83b Qz78e.
Import Qz83c ProtectedGlobal.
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
End Qz83d.

Module Qz83e.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Import Qz830.
Import Qz831.
Import Qz832.
Import Qz833.
Import Qz834.
Import Qz835 Qz836.
Import Qz837 Qz838.
Import Qz9e Qz78c Qz78b.
Import Qz839.
Import Qz83a.
Import Qz83b Qz78e.
Import Qz83c ProtectedGlobal.
Import Qz83d.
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
End Qz83e.

Module Qz83f.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Import Qz830.
Import Qz831.
Import Qz832.
Import Qz833.
Import Qz834.
Import Qz835 Qz836.
Import Qz837 Qz838.
Import Qz9e Qz78c Qz78b.
Import Qz839.
Import Qz83a.
Import Qz83b Qz78e.
Import Qz83c ProtectedGlobal.
Import Qz83d.
Import ast.
Import Qz83e Qz794.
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
(forall start,mapped start ->reached Qz1e.entry_call start payload_split_binding s ->8<=w2n hp ->
below_split_array s b hp) /\
evaluate(payload_split_tail,b)=(Some(panSem.Return out),last) /\memory last=memory t /\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap E;rewrite payload_split_instruction in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:Qz81.entry_call s (strlit "ssz_split_var_list") [payload_tx_start;payload_tx_bytes;panLang.Const(n2w 9223372036854775807)] pc ls rt) by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite Args,Look,Zero in E;discriminate E).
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
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached Qz1e.entry_call start split_ssz_body st) by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);
exact(installed_split_prefix start st z _ hp Ms M R H ltac:(lia) Call) end.
Qed.
End Qz83f.

Module Qz840.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qz1f7 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz7e4 Qz7e7 Qz7c5 Qz7e5 Qz7e6 Qz3ae Qz3ac Qz7c1 Qz5be Qz319 Qz2f0 Qz2f1 Qz2db.
Import Qz7e8 Qz7c2 Qzaa.
Import Qz7f7 Qz454 Qz3ad Qz3b7 Qz7f8.
Import Qz7fa.
Import Qz7fb Qz1d.
Import Qz801 Qz7ee Qz7e9.
Import Qz170 Qz7ea Qz7ec Qz7f5.
Import Qz805 Qz7fe Qz800 Qz7f9 Qz804.
Import Qz806 Qz807.
Import Qz808.
Import Qz809.
Import Qz80a Qz41 Qz30a.
Import Qz80b Qz7ef Qz6 Qz26.
Import Qz80d Qz80e Qz810 Qz80f.
Import Qz811.
Import Qz814 Qz791.
Import Qzd Qz796 Qz797 Qz798.

Import Qz816 Qz365 Qz8f.
Import Qz817 Qz799.
Import Qz35d Qz50 Qz7a4.
Import Qz815 Qz818.
Import Qz819.
Import Qz81a.
Import Qz81b Qz81c Qz7a9.
Import Qz81d Qz7a5.
Import Qz81e.
Import Qz81f Qz80f Qz821.
Import Qz822.
Import Qz823 Qz824.
Import Qz825.
Import Qz826 Qz810.
Import Qz827.
Import Qz806.
Import Qz828 Qz829.
Import Qz82a.
Import Qz80c Qz80b Qz7f Qzc Qz10.
Import Qz82b Qz80a.
Import Qz82c.
Import Qz82d Qz82e.
Import Qz82f.
Import Qz830.
Import Qz831.
Import Qz832.
Import Qz833.
Import Qz834.
Import Qz835 Qz836.
Import Qz837 Qz838.
Import Qz9e Qz78c Qz78b.
Import Qz839.
Import Qz83a.
Import Qz83b Qz78e.
Import Qz83c ProtectedGlobal.
Import Qz83d.
Import ast.
Import Qz83e Qz794.
Import Qz83f.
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
End Qz840.

Module Qz841.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz4d Qz8f Qz321.
Import Qz817 Qz799 Qz41 Qzd Qz796.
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
End Qz841.

Module Qz842.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz5 Qz3 Qz1 Qz4a Qz67 Qz74 Qz40 Qze0 Qz9e Qz51 Qze7 Qz50 Qz150 Qz42 Qz16d Qz8c Qz793 Qz7a6.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e3 Qz815 Qz791 Qz840 Qz83f.
Import Qz4d Qz8f Qz321.
Import Qz817 Qz799 Qz41 Qzd Qz796.
Import Qz790 Qz841 Qz81b Qz81 Qze3.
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
End Qz842.

Module Qz843.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79c Qzd Qz817 Qz799 Qz41 Qz8f Qz173 Qz796 Qz35d Qz792.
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
End Qz843.

Module Qz844.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz842 Qz843 Qz79c Qz79b Qz1c6 Qz82 Qz4f5 Qz55 Qz2ac Qz8f.
Definition new_request_offsets:=["o_pl";"o_vh";"o_rq"].
Lemma request_offset_instructions:payload_offsets_site=store_payload_offsets 0 new_request_offsets (Seq check_request_offsets input_payload_binding).
Proof. reflexivity. Qed.
Theorem checked_request_binding {F}(start s t:state 64 F) scratch lo vh rq len ret:
mapped start ->reached Qz1e.entry_call start payload_offsets_site s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+24<dimword 64 ->
has_word s(strlit "o_pl")lo ->has_word s(strlit "o_vh")vh ->has_word s(strlit "o_rq")rq ->has_word s(strlit "nlen")len ->
evaluate(payload_offsets_site,s)=(Some(panSem.Return ret),t) ->
exists b,reached Qz1e.entry_call start input_payload_binding b /\evaluate(input_payload_binding,b)=(Some(panSem.Return ret),t) /\
locals b=locals s /\globals b=globals s /\w2n lo<=w2n vh /\w2n vh<=w2n rq /\w2n rq<=w2n len.
Proof.
intros M Site Sc Fit Lo Vh Rq Len E;rewrite request_offset_instructions in E,Site.
set(v:=fun k:string=>if bool_decide(k="o_pl") then lo else if bool_decide(k="o_vh") then vh else rq).
assert(V:forall k,In k new_request_offsets ->has_word s(strlit k)(v k)) by(intros k [<-|[<-|[<-|[]]]];[exact Lo|exact Vh|exact Rq]).
destruct(store_payload_offsets_sound new_request_offsets 0 _ s t scratch v ret Sc V ltac:(change(w2n scratch+0+8*3<dimword 64);lia) E)
as(c & Lc & Gc & (E0 & E1 & E2 & _) & _ & Path & Run).
destruct(returning_sequence check_request_offsets input_payload_binding _ _ _ eq_refl Run) as(b & Check & Body).
pose proof(Path _ _ Site) as Rc;pose proof(proj1(path_mapped _ _ _ _ M Rc)) as C.
assert(R:reached Qz1e.entry_call start input_payload_binding b) by(eapply reached_child;[exact Rc|exact(seq_right_run _ _ _ _ Check)]).
destruct(request_interval_order c b scratch lo vh rq len C ltac:(rewrite Gc;exact Sc) ltac:(unfold has_word;rewrite Lc;exact Len) E0 E1 E2 Check) as(A & B & D).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 5) check_request_offsets eq_refl c b _ C Check) as Clean.
assert(Lb:locals b=locals c) by(destruct(ordinary_call_exit _ _ _ _ _ Check Logic.I) as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists b;split;[exact R|];split;[exact Body|];split;[congruence|];split;[exact(eq_trans(f_equal snd Clean)Gc)|auto].
Qed.
End Qz844.

Module Qz845.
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
Import Qz5 Qz3 Qz1 Qz4a Qz74 Qze0 Qze7 Qz150 Qz42 Qz8c Qz81 Qz18 Qz4f Qz4f5 Qz82 Qz78a Qz78b Qz78c Qz78d Qz779 Qz26 Qz5f3 Qz64 Qz1c Qz41 Qz365 Qz3b8 Qzf7 Qz7a2 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz79e Qz55 Qz7b5 Qz7b4 Qz7b6 Qze0 Qz9e Qz8f Qz4d Qz40.
Import Qz67 Qz7c6 Qz79f Qz7a0 Qz2ac Qz1c6 Qz82 Qz7ab Qz4f Qz51 Qz159.
Import Qz1c5 Qzd4 Qz7a1 Qz79c Qz79a Qze1 Qz4a Qz1af Qz792 Qz791.
Import Qz64 Qz7a2.
Import Qz7c7 Qz1f1 Qz1f0 Qz8c Qz4c Qz50.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import Qz7c9 Qz23 Qza Qz278.
Import Qz7ca Qz7c8 Qz1f7 Qz7e1 Qz7e2 Qz844 Qz51 Qz4f Qz2ac.
Definition request_decoder_view input (start final:state 64 HostMemory) base scratch:=
let si:=heap_next base(n2w(LENGTH input)+n2w 8)%w in let pl:=heap_next si(n2w 96) in let np:=(base+n2w 18)%w in
exists b z n ret,reached Qz1e.entry_call start request_payload_declarations b /\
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
reached Qz1e.entry_call(set_clock k s0)input_call s ->evaluate(input_call,s)=(None,t) ->
payload_start input=62.
Proof.
intros D At Run;destruct(installed_decoder_bytes input ctxt s0 k s t D At Run) as(base & scratch & _ & Bytes).
assert(M:mapped(set_clock k s0)) by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
exact(decoded_payload_coordinate input (set_clock k s0) t base scratch M Bytes).
Qed.
End Qz845.

Module Qz846.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qze7 Qze0.
Import Qz3b5 Qz3b6 Qze6 Qzf7.
Import Qz3b7 Qz3b8.
Import Qz42 Qzd4 Qz3b9 Qz67 Qz68 Qz3ba Qz63 Qz4f Qz9f Qz55 Qz3bc Qz4a0 Qz8c Qz4a Qz9d Qz18 Qz2e8 Qz382 Qzef.
Import Parameters.
Import lemmas.
Import Qz4a1 Qza1 Qzd0.
Import Qz51 Qz4a2 Qz4a6 Qz50 Qz74 Qz4a5 Qz376 Qz385 Qz384.
Import Qz4a7.
Import Qz4a8.
Import Qz4f6 Qz197 Qz389 Qzf5 Qz320 Qz1c6 Qz334 Qz3ab Qz2b5 Qz335 Qz76.
Import Qz4d Qz4f7 Qz36e Qz19b Qz75 Qz90 Qz9a.
Import Qzfc Qz2e9 Qz199 Qz1c7 Qz4f8 Qz19d Qz37f Qz4fa Qz4f9.
Import Qz4fb Qz4fc Qz3ba Qz17a Qz17b Qz4fd Qz3b2 Qz415 Qz3b5.
Import Qz4fe Qze3.
Import Qz4ff.
Import Qz150 Qz8f Qz158 Qz50e Qz5af Qz5b2 Qz5b6 Qz5a4 Qz515 Qz5ae Qz5b7 Qz5b0 Qz189 Qz159 Qz50c Qz50f Qz514 Qz184.
Import alignment.
Import Qz5bb Qz17c Qz2c8 Qz54b Qz182 Qz2.
Local Opaque guest_table guestAst evaluate.
Import Qz5bc Qz5f3 Qz73.
Import Qz601.
Import Qz5af Qz5b6.
Import Qz606 Qz3ab Qz41.
Import Qz76e Qz607 Qz5ba.


Import Qz76f Qz2ac.
Import Qz770 Qz777.
Import Qz77c Qz77b Qz378 Qz41a Qz414 Qz416 Qz41b Qz77d Qz16d.
Import Qz77e Qz7 Qz1c Qz772 Qzdf.
Import Qz77f Qz44f.
Import Qz1a Qz156 Qz4a Qz1 Qz64.
Import asm.
Import Qz780 Qz69f Qz40 Qz2cb Qz778.
Import Qz781.
Import Qz782 Qz5c.

Import Qz783 Qz784 Qz785 Qz171.
Import Qz1c6 Qz74.
Import Qz786.
Import Qz362.
Import Qz787 Qz1c5.
Local Definition decoder:=function_body guestFn_decode_payload.
Import Qz788 Qz289.
Import Qz82 Qz4f5 Qz56 Qz30b Qz30e Qz30f.

Import Qz41 Qz4a Qz74.
Import Qz26 Qz78a Qz78b Qz779.
Import Qz78c Qz5f3.
Import Qz78d Qz4d.
Import Qz790 Qz791 Qz16d Qz9e.
Import Qz792 Qz793 Qz78f.
Import Qz795.
Import Qz79a Qz79b.
Import Qz79c.
Import Qz79d.
Import Qz79f Qz79e.
Import Qz7a0.
Import Qz7a1 Qz796.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qz7a2 Qz7a3 Qze Qz129.
Import Qz7b8 Qz7b4 Qz7b9 Qz7ab.
Import Qz7ba Qz7bc Qz7bb Qz1fc.
Import Qz7bd Qz726 Qza Qz204 Qz9 Qz9a.
Import Qz7be Qz7c3 Qz7c4 Qz7c2 Qz7bf Qz7c0 Qz23 Qz450 Qz223 Qz278 Qz72a Qz44a.
Import Qz77f.
Import Qz7c5 Qz7ca Qz7c9 Qz1f1 Qz7df Qz27e Qz7cc Qz1f7.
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
match goal with En:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ attempt_excluded_callers _ _ _ _ _ _ C En eq_refl) as No end.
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
Import Qz845 Qz1f0.
Definition request_admitted input:= (request_start input =? 18) && (payload_start input =? 62) && (guest_input_length input <=? 134217712).
Theorem installed_attempt_admitted input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1e.entry_call(set_clock k s0)(function_body guestFn_run_attempt) u ->request_admitted input=true.
Proof.
intros D Path;set(start:=set_clock k s0) in *.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached Qz1e.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_attempt_crosses_decoder HostMemory _ start _ u _ M Site Tail attempt_mark_body) as(d & c & At & Run & Suffix).
unfold request_admitted;apply andb_true_iff;split.
- apply andb_true_iff;split;apply N.eqb_eq;[exact(installed_request_start input ctxt s0 k d c D At Run)|exact(installed_payload_start input ctxt s0 k d c D At Run)].
- apply N.leb_le;exact(installed_copy_limit input ctxt s0 k d c D At Run).
Qed.
Import Qz227.
Lemma skipped_attempt_work input out:request_admitted input=false ->input_work_budget input out (attempt_entry_grade 0).
Proof.
intro Skip;apply installed_attempt_budget;intros ctxt s0 k res t C D Run O u r v j Path.
pose proof(installed_attempt_admitted input ctxt s0 k u D Path);congruence.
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
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qzc8 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz81 Qz219 Qz204 Qz221.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import Qz207 Qz222 Qz223 Qz277 Qz227 Qz226 Qz1e Qz23 Qz218 Qz208.
Import Qz278 Qz27e.
Import Qz7df.
Definition capped_phase_score si ph eb:=installed_attempt_score(capped_fixed_work+si+ph+eb).
End Qz847.

Module Qz848.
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
Import Qz5 Qz3 Qz1 Qz13 Qz43 Qz64 Qz5c Qz1c Qz50 Qz9d Qz9c Qzf0 Qzd0 Qz4a Qz4d Qz8f Qz5f Qz4f.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz386 Qz35 Qz36 Qz7f Qzc Qz10 Qz80 Qzc7 Qzce Qzb5 Qzcb Qz12 Qzc9 Qzcd Qz2 Qz26 Qz6 Qz2a Qz18 Qzc8 Qz12f.
Import Qz387 Qz107 Qz120 Qz11.
Import Qz388.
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
End Qz848.

Module Qz849.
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
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.

Import Qz207 Qz37 Qz5c Qz204 Qz81.
Import Qz27e Qz282 Qzb7.
Import Qz283 Qz848 Qz388.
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
End Qz849.

Module Qz84a.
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
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.

Import Qz207 Qz37 Qz5c Qz204 Qz81.
Import Qz27e Qz282 Qzb7.
Import Qz283 Qz848 Qz388.
Import Qz849.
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
End Qz84a.

Module Qz84b.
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
Import Qz7 Qz1 Qz3 Qz80 Qz107 Qzcb Qzc Qz18 Qz5 Qzb Qzc7 Qz12f Qz147 Qzcd Qz7f Qz9 Qza Qz194 Qz2 Qz12 Qz11 Qz10.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics Parameters.
Import Qz202 Qz203 Qz201 Qzcc Qz1f9 Qz193 Qz167 Qzb5.
Import Qz204.
Import Qz206 Qz20 Qzc8 Qz27 Qz1f.
Import list.

Import Qz207 Qz37 Qz5c Qz204 Qz81.
Import Qz27e Qz282 Qzb7.
Import Qz283 Qz83 Qz38 Qz76.
Import Qz285.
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
End Qz84b.

Module Qz84c.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import Qz846 Qz1f1 Qz1f0.
Import Qz453 Qz847 Qz7df Qz1f7 Qz72a Qz277 Qz227 Qz223.
Import Qz23 Qz849 Qz84a Qz84b.
Definition capped_header_block_score update digest block :=
capped_phase_score init_segment_work (header_fixed_work+2*sized_trie_work update digest) block.
Theorem capped_header_block_certificate update digest block:
(forall input,declaredGasLimit input<=200000000 -> forall out events,
sourceBehaviour input=Terminate out events -> coveredOutcome out -> request_start input=18 ->payload_start input=62 ->le64 input 474<=200000000 ->guest_input_length input<=134217712 ->
forall ctxt s0 k res t, decs_stcnames [] guestAst=Some ctxt ->
evaluate_decls(set_structs ctxt(sourceInitialState input)) guestAst=Some s0 ->
panSem.evaluate(Qz1e.entry_call,set_clock k s0)=(res,t) ->source_outcome res out ->
let start:=set_clock k s0 in let root:=Qz1e.entry_call in
reached_budget root start (function_body guestFn_mpt_set) update /\
reached_budget root start (function_body guestFn_mpt_root) digest /\
reached_budget root start (function_body guestFn_execute_block) block) ->
Certificate(with_budget baselineSubmission(capped_header_block_score update digest block))
(finite(capped_header_block_score update digest block)).
Proof.
intro Paid;apply(half_native_certificate (attempt_entry_grade (capped_fixed_work+init_segment_work+(header_fixed_work+2*sized_trie_work update digest)+block))).
intros input Gas out events E O.
destruct(N.ltb_spec 1073741808 (guest_input_length input)) as[Big|Fits].
- intros ctxt s0 k res t j C D Run Outcome Work.
pose proof(oversized_input_work input out Big ctxt s0 k res t j C D Run Outcome Work) as Bound.
rewrite attempt_entry_fixed;change oversized_entry_price with 3262348592921021522241898631628 in Bound;lia.
- destruct(request_admitted input) eqn:Allowed.
2:{ intros ctxt s0 k res t j C D Run Outcome Work;pose proof(skipped_attempt_work input out Allowed ctxt s0 k res t j C D Run Outcome Work) as Bound;rewrite attempt_entry_fixed in Bound |- *;lia. }
unfold request_admitted in Allowed;apply andb_true_iff in Allowed as(Hdr & S);apply andb_true_iff in Hdr as(A & P);apply N.eqb_eq in A,P;apply N.leb_le in S.
assert(Budget:le64 input 474<=200000000) by(change(le64 input(payload_start input+412)<=200000000) in Gas;rewrite P in Gas;exact Gas).
apply installed_attempt_budget;intros ctxt s0 k res t C D Run Outcome.
apply(capped_reached_attempt Qz1e.entry_call (set_clock k s0) init_segment_work (header_fixed_work+2*sized_trie_work update digest) block).
+ apply reached_state_init_price;intros st Path _;exact(installed_initializer_arenas input ctxt s0 k D st Path).
+ destruct(Paid input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome) as(U & R & _);apply header_budget_from_indexed_trie;exact(sized_indexed_trie_budget _ _ _ _ U R).
+ destruct(Paid input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome) as(_ & _ & B);exact B.
Qed.




Local Opaque header_fixed_work trie_fine_work sized_trie_work init_segment_work capped_fixed_work.
End Qz84c.

Module Qz84d.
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
Import Qz336 Qz16 Qz50 Qz4a Qz42.
Import SourceSemantics Parameters.
Import lemmas.

Import Qz170 Qz1c6 Qz7ce Qz51.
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
End Qz84d.

Module Qz84e.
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
Import Qz336 Qz16 Qz50 Qz4a Qz42.
Import SourceSemantics Parameters.
Import lemmas.

Import Qz170 Qz1c6 Qz7ce Qz51.
Import Qz84d Qz86.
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
End Qz84e.

Module Qz84f.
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
Import Qz336 Qz16 Qz50 Qz4a Qz42.
Import SourceSemantics Parameters.
Import lemmas.

Import Qz170 Qz1c6 Qz7ce Qz51.
Import Qz84d Qz86.
Import Qz1c Qz84e Qzb3 Qz89 Qz18.
Fixpoint capped_after_reset allow key (p:prog 64) := match p with
| Seq a b=>Qz42.framed key a && capped_after_reset allow key b
| If _ a b=>capped_after_reset allow key a && capped_after_reset allow key b
| Dec name _ _ b=>bool_decide(name<>key) && capped_after_reset allow key b
| DecCall name _ f args b=>if bool_decide(f=strlit "scratch_alloc") then
scratch_args args && scratch_header_written name b && globals_check allow b
else bool_decide(name<>key) && capped_after_reset allow key b
| _=>Qz42.framed key p end.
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
End Qz84f.

Module Qz850.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qz10 Qz11 Qzf Qzc.
Open Scope N_scope.

Import Qzb3 Qz7e Qz18 Qz7f.
Import Qz7c Qz20 Qz28.

Import Classical.
Import mlstring.
Import Qz84f Qz84e Qz88 Qz87 Qz207 Qz2b1.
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
End Qz850.

Module Qz851.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Parameters.
Import Qz369 Qz41 Qz5c Qz51.
Import Qz10 Qz337 Qz5f0 Qz5ef Qz5f4 Qz5ee.
Import Qzb3 Qz5f5 Qz850 Qz84e Qz120 Qz7da Qzcb Qz11 Qz5f1.
Definition counted_down:=4+(4+segment_price erase_step erase_step_ticks)*mapped_scratch_limit.
Definition counted_up:=4+(4+segment_price erase_unwind unwind_step_ticks)*frame_count_limit.
Definition counted_delete_price:=Eval vm_compute in (2+(2+(2+(1+(counted_down+(1+(counted_up+2))))))).


Local Opaque segment_price.
End Qz851.

Module Qz852.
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
Import Qz3 Qz1 Qz51 Qz4d Qz5 Qz64 Qz9d Qzf4 Qz1a Qz2 Qz1c Qz4a Qz8f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz156 Qz67 Qz9f Qz63 Qzf0 Qz359 Qz86 Qz16a Qz18 Qz35c.
Import Qz35a Qz65 Qz50.
Import Qz9a Qzf5.
Import Qz99 Qz4f Qz8e.
Import Parameters.
Import alist.
Import Qz35d Qz35e Qz35f Qz4a Qz9a Qz67 Qz40.
Import Qz360.
Import Qz81 Qz1 Qz2 Qz42 Qz51 Qz64 Qz1c Qz363.
Import Qz364 Qz55 Qz56 Qzd4 Qz365.
Import Qz366 Qz367 Qzc3.
Import Qz368 Qze1.
Import Qz7e Qz7c Qz207 Qz7f Qz28 Qz2d7 Qz2b1 Qz2ae Qz18 Qzc Qzb Qz2b0.
Import Qz369 Qzb3 Qzc7 Qz80 Qz2d8 Qz1d6 Qz76 Qzb7 Qz1ee Qz7b.
Import Qz1e Qz723 Qz6d8 Qz2d6 Qz75a.
Import Qz76c.
Import Qz397.
Import Qz851 Qz5f5 Qz5f1 Qz2ac.
Definition counted_set_table:=fold_left add_counted_call trie_wrappers (trie_ops_table
|+ (strlit "_mpt_insert_node",fallback_entry_price) |+ (strlit "_mpt_delete_node_body",counted_delete_price)).
Definition counted_set_price:=Eval vm_compute in match normal_lookup counted_set_table(strlit "mpt_set") with Some n=>n|None=>0 end.
End Qz852.

Module Qz853.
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
Import Qz6dc Qz397.

Local Opaque evaluate.








Definition unit_fill_iterations:=1073392291.
End Qz853.

Module Qz854.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import Qz846 Qz1f1 Qz1f0.
Import Qz453 Qz847 Qz7df Qz1f7 Qz72a Qz277 Qz227 Qz223.
Import Qz23 Qz849 Qz84a Qz84b.
Import Qz5 Qz84c Qz35a.
Import Qz852 Qz5f5 Qz5f1.
Import Qz2b1 Qz6dc Qz397 Qz723 Qz7f Qz80 Qz1ee Qz76 Qz7e Qz2d7 Qz7c Qz369 Qzc Qz1d6 Qzb7 Qz2d8 Qzc7 Qz7b.
Import Qz2b0 Qz207.
Import Qz853.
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
End Qz854.

Module Qz855.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz2f8 Qz2f9.
Import Qz2fa.
Import alignment.
Import Qz2fb Qz2fd Qz2fa.
Import Qz2fe.
Import alignment.
Import Qz2ff Qz2fc Qzfc Qz2ad Qz80 Qz11.
Import Qz4e5 Qz4dc Qz4e4 Qz302 Qz300 Qz303 Qz2f6 Qz2f5 Qz63 Qz301.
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
Import Qz301.
Definition full_inverse_initialized {F} (s:state 64 F):=forall u,caller_path inverse_driver_mark inverse_driver u Qz2ad.inverse_body s ->installed_full_workspace u.
Theorem full_initialized_inverse_work {F} (s t:state 64 F) r k:
mapped s ->full_inverse_initialized s ->evaluate(Qz2ad.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps Qz2ad.inverse_body s=Some k ->k<=inverse_cost.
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
End Qz855.

Module Qz856.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz2f8 Qz2f9.
Import Qz2fa.
Import alignment.
Import Qz2fb Qz2fd Qz2fa.
Import Qz2fe.
Import alignment.
Import Qz2ff Qz2fc Qzfc Qz2ad Qz80 Qz11.
Import Qz4e5 Qz4dc Qz4e4 Qz302 Qz300 Qz2f5 Qz63 Qz301.
Import Qz67 Qz4f Qz303 Qz2f6 Qz2ac Qz197.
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
End Qz856.

Module Qz857.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz2f8 Qz2f9.
Import Qz2fa.
Import alignment.
Import Qz2fb Qz2fd Qz2fa.
Import Qz2fe.
Import alignment.
Import Qz2ff Qz2fc Qzfc Qz2ad Qz80 Qz11.
Import Qz4e5 Qz4dc Qz4e4 Qz302 Qz300 Qz2f5 Qz63 Qz301.
Import Qz67 Qz4f Qz303 Qz2f6 Qz2ac Qz197.
Import Qz856.
Lemma first_alloc_pointer {F} key keys body (s u:state 64 F):mapped s ->
caller_path inverse_driver_mark inverse_driver u (alloc_prefix(key::keys)body) s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros M P;cbn [alloc_prefix] in P;rewrite driver_shape in P;inversion P;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as (vs & Args & Look & _) end;injection Args as <-.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>destruct(raw_alloc_call s _ _ _ _ _ M Look H) as (p & Ptr & _);eauto end.
Qed.
Theorem raw_inverse_workspace {F} (s u:state 64 F):mapped s ->
caller_path inverse_driver_mark inverse_driver u Qz2ad.inverse_body s ->
exists hp st ls,mapped st /\locals st=raw_bind hp 0 array_names ls /\
w2n(raw_base hp 6)<=w2n heap_limit /\caller_path inverse_driver_mark inverse_driver u initialized_body st.
Proof.
intros M P;change Qz2ad.inverse_body with (function_body guestFn_fq12_inv) in P;rewrite checked_allocation_prefix,driver_shape in P;inversion P;subst.
match goal with T:caller_path _ _ _ _ ?st|-_=>set(entry:=st) in T;rewrite <-driver_shape in T;rename T into Tail end.
assert(Map:mapped entry).
{ unfold entry;match goal with H:evaluate(_,?ent)=(Some(panSem.Return _),_)|-_=>exact(mapped_preserved _ ent _ _ H (M:mapped ent)) end. }
destruct(first_alloc_pointer (strlit "r0") (List.tl array_names) initialized_body entry u Map Tail) as (hp & Ptr).
destruct(raw_allocation_path hp array_names 0 entry u initialized_body Map Ptr Tail) as (st & Ms & Loc & Bound & Init).
exists hp,st,(locals entry);split;[exact Ms|split;[exact Loc|split;[exact(Bound ltac:(discriminate))|exact Init]]].
Qed.
End Qz857.

Module Qz858.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz40 Qz64 Qz137 Qz122 Qz135 Qz136 Qz138 Qz139.
Open Scope N_scope.
Import Ast.
Import Qz219 Qz81 Qz146 Qz21f Qz145 Qzc7 Qzb7.
Import Qz221 Qz21a Qz7f Qz10 Qzc Qz18.
Import Qze0 Qz40 Qz2a7.
Import extra.
Import Qz2a8 Qz42 Qzb3 Qzb6.
Import Qz2a9 Qz21e Qz146 Qz21a Qz21f Qz134 Qz129 Qzfe Qz11c Qz12d.
Import Qz2ae Qz82 Qz56 Qz41 Qz125 Qz12a Qzdb Qz128 Qzdd Qz109 Qz68 Qz12c.
Import lemmas.
Import Qz2f8 Qz2f9.
Import Qz2fa.
Import alignment.
Import Qz2fb Qz2fd Qz2fa.
Import Qz2fe.
Import alignment.
Import Qz2ff Qz2fc Qzfc Qz2ad Qz80 Qz11.
Import Qz4e5 Qz4dc Qz4e4 Qz302 Qz300 Qz303 Qz2f6 Qz2f5 Qz63 Qz301.
Import Parameters SourceSemantics.

Import alignment.
Import Qz16 Qz4e6 Qz2f7 Qz122 Qz51.
Import Qz855 Qz4e7 Qz857 Qz856 Qz4f Qz4a.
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
mapped s -> evaluate(Qz2ad.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work statement_steps Qz2ad.inverse_body s=Some k ->k<=Qz2ad.inverse_cost.
Proof.
intros M E NT W;apply(full_initialized_inverse_work s t r k M);try assumption.
intros u Path;destruct(raw_inverse_workspace s u M Path) as (hp & st & ls & Map & Loc & Bound & Init).
assert(Ptr:has_word st(strlit "r0") hp) by(unfold has_word;rewrite Loc;cbn [raw_bind array_names List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(initialized_base_access st u hp Map Ptr Init) as Dom.
assert(Space:inverse_space hp).
{ split;[exact(proj1(ordinary_cell _ Dom))|split;[rewrite(raw_layout_value hp 6 Dom ltac:(lia)) in Bound;exact Bound|exact(ordinary_aligned_cell hp Dom)]]. }
refine(allocated_full_workspace u hp _ Space (layout_after_initialization st u hp (raw_workspace_layout st hp ls Dom Loc) Init)).
exact(Qz2ac.path_mapped _ _ _ _ Map (path_visits _ _ _ _ _ Init _ _ (reached_root initialized_body st))).
Qed.
End Qz858.

Module Qz859.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qzcf Qzb Qz76 Qzb7 Qz80 Qz1d6 Qz303 Qz2ad Qz2f5 Qz63 Qz1 Qz7f.
Import alignment.
Import Qz721 Qz855.
Import Qz858.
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
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qz721 Qz1b3 Qz1b4 Qz161 Qz162 Qz7f Qz76 Qz1d6 Qz80 Qzc Qzb.
Import Qz722 Qz195 Qz2e2 Qz720 Qz280.
Import Qz725.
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
End Qz859.

Module Qz85a.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Import Qz71d Qz720.
Import Qz721 Qz290 Qz173.
Import Qz722 Qz2e2 Qzc7.
Import Qz2b0 Qz2d8.
Import Qz27e Qz204 Qz227 Qz277.
Import HostMemory.
Import Qz1b3.
Import Qz723 Qz724 Qz725 Qz35a Qz1f7 Qz72a.
Import Qz72b Qz453.
Import Qz731 Qz1 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz3e1 Qz73c Qz73d.
Import Qz73e Qz759.
Import Qz161.
Import Qz2d6 Qz75a Qz76d Qz397.
Import Qz854 Qz852 Qz5f5 Qz5f1 Qz84c Qz847 Qz849 Qz84a.




Definition unit_state_root_quote:=full_root_calc counted_set_price unit_root_price from_witness_work.
Definition unit_state_root:=Eval vm_compute in match unit_state_root_quote with Some n=>n|None=>0 end.












Local Opaque sorted_bal_price capped_word_price unit_state_root counted_access_price full_root_calc transaction_cost incorporation_work capped_message_price.
End Qz85a.

Module Qz85b.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import Qz846 Qz1f1 Qz1f0.
Import Qz453 Qz847 Qz7df Qz1f7 Qz72a Qz277 Qz227 Qz223.
Import Qz23 Qz849 Qz84a Qz84b.
Import Qz5 Qz84c Qz35a.
Import Qz852 Qz5f5 Qz5f1.
Import Qz2b1 Qz6dc Qz397 Qz723 Qz7f Qz80 Qz1ee Qz76 Qz7e Qz2d7 Qz7c Qz369 Qzc Qz1d6 Qzb7 Qz2d8 Qzc7 Qz7b.
Import Qz2b0 Qz207.
Import Qz853.
Import finite_map.
Import string.
Import mlstring.
Import Qz85a Qz854.

Local Opaque trie_ops_table segment_price guest_table panSem.evaluate.




Local Transparent guest_table panSem.evaluate.
End Qz85b.

Module Qz85c.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Import Qz71d Qz720.
Import Qz721 Qz290 Qz173.
Import Qz722 Qz2e2 Qzc7.
Import Qz2b0 Qz2d8.
Import Qz27e Qz204 Qz227 Qz277.
Import HostMemory.
Import Qz1b3.
Import Qz723 Qz724 Qz725 Qz35a Qz1f7 Qz72a.
Import Qz72b Qz453.
Import Qz731 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz3e1 Qz73c Qz73d.
Import Qz73e Qz759.
Import Qz161.
Import Qz2d6 Qz75a Qz76d Qz397.
Import Qz852 Qz5f5 Qz5f1 Qz84c Qz847 Qz849 Qz84a.
Import Qz859 Qz85a Qz854 Qz85b Qz23 Qz846 Qz1f1 Qz1f0.
Import Qzc Qz1 Qze3 Qzb3 Qz5f6 Qz282 Qz1c7 Qz7f Qz27c Qz450.
Definition window_rows processing:=(row_fixed+processing)*(1+transaction_capacity).
Lemma window_transaction_loop {F} root(start:state 64 F) processing:
reached_budget root start tx_body processing ->reached_budget root start tx_loop(4+window_rows processing).
Proof.
intros P s r t k At M E Good Work.
pose proof(Qz286.priced_row root start processing P) as Price.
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
Theorem execute_from_window {F} root (start:state 64 F) update digest processing other:
outside_obligations root start other ->
reached_budget root start (function_body guestFn_mpt_set) update ->
reached_budget root start (function_body guestFn_mpt_root) digest ->
reached_budget root start tx_body processing ->
reached_budget root start block_body (block_work_total(window_block_sites update digest processing other)).
Proof.
intros Others U R Processing;apply reached_block_work.
- intros f args p sh Member D;unfold window_block_sites;destruct(bool_decide(f=loop_name)) eqn:Loop.
{ apply bool_decide_spec in Loop;subst;contradiction block_loop_label. }
destruct(bool_decide(f=strlit "build_mpt_indexed")) eqn:Trie.
+ apply bool_decide_spec in Trie;subst.
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One))) by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _ <- _;exact(sized_indexed_trie_budget root start update digest U R).
+ apply(Others f args p sh Member);[intros ->;assert(B:bool_decide(strlit "build_mpt_indexed"=strlit "build_mpt_indexed")=true) by(apply bool_decide_spec;reflexivity);congruence|exact D].
- apply window_transaction_loop,Processing.
Qed.








Local Opaque sorted_bal_price capped_word_price unit_state_root counted_access_price full_root_calc transaction_cost incorporation_work capped_message_price.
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
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz6e1.
Import Qz6e2 Qz337 Qz6e5 Qz6e6.


Import Qz1c5 Qz39a Qz389 Qz35d Qz520 Qz415 Qz64 Qz42 Qz5d9 Qz382 Qz42a Qz3fc Qz365.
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
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz6e1.
Import Qz6e2 Qz337 Qz6e5 Qz6e6.


Import Qz6e7 Qz520 Qz6eb Qz6e9.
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
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz6e1.
Import Qz6e2 Qz337 Qz6e5 Qz6e6.


Import Qz6e7 Qz85d Qz6eb Qz85e Qz520.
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
End Qz85f.

Module Qz860.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f2 Qz6f1 Qz85e.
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
End Qz860.

Module Qz861.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz860 Qz6f4.
Import Qz6f5.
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
End Qz861.

Module Qz862.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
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
End Qz862.

Module Qz863.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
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
End Qz863.

Module Qz864.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz516.
Import Qz11c Qz520 Qz6e7 Qz1c5 Qz39a.
Import Qz6ee Qz6ed Qz6e8 Qz51e.
Import Qz6ef.
Import Qz6f0.
Import Qz6f1 Qz6f3 Qz51d Qz6f2 Qz184 Qz153 Qz152 Qz519 Qz42.
Import Qz861 Qz6f5.
Import Qz862.
Import Qz863.
Import Qz51b Qz158 Qz18a.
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
End Qz864.

Module Qz865.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz2d Qz14f Qz150 Qz7f Qzc7 Qzc Qzf.
Import Qz151 Qz51e Qz524.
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
End Qz865.

Module Qz866.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz2d Qz14f Qz150 Qz7f Qzc7 Qzc Qzf.
Import Qz151 Qz51e Qz524.
Import Qz51a Qz865 Qz6ed.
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
End Qz866.

Module Qz867.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz2d Qz14f Qz150 Qz7f Qzc7 Qzc Qzf.
Import Qz151 Qz51e Qz524.
Import Qz866 Qz6f5 Qz152 Qz18a Qz158 Qz8f Qz184.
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
End Qz867.

Module Qz868.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz150.
Import Qz160.
Import Qz14f Qz18 Qz7f Qzf Qzc Qz10 Qz73.
Import Qz161 Qz81 Qz162.
Import Qz6e1.
Import Qz6e2 Qz337 Qz6e5 Qz6e6.


Import Qz6e7 Qz85d Qz6eb Qz85e Qz520.
Import Qz6ed Qz85f Qz864 Qz863 Qz6f5.
Import Qz867.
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
End Qz868.

Module Qz869.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd0 Qz40 Qz3 Qz5 Qz1 Qz8c Qza1 Qzde Qz54 Qz4d Qz67 Qz20 Qz14a Qz42.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz14b Qz19 Qzd4 Qz50 Qzf0.
Import asm.
Import Qz14c Qzf4 Qz51 Qzd1.
Import Qz14d Qz41.
Import Qz14e.
Import Qz2d Qz14f Qz150 Qz7f Qzc7 Qzc Qzf.
Import Qz151 Qz51e Qz524.
Import Qz51a Qz865 Qz6ed.
Import Qz18 Qz10 Qz866 Qz867 Qz868 Qz6f5 Qz863 Qz161.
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
End Qz869.

Module Qz86a.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import Qz208 Qz1e Qz3 Qz18 Qz63 Qz81 Qz218 Qz278 Qz281 Qz285 Qz283.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d Qz5.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz71c.
Import Qz71d Qz720.
Import Qz721 Qz290 Qz173.
Import Qz722 Qz2e2 Qzc7.
Import Qz2b0 Qz2d8.
Import Qz27e Qz204 Qz227 Qz277.
Import HostMemory.
Import Qz1b3.
Import Qz723 Qz724 Qz725 Qz35a Qz1f7 Qz72a.
Import Qz72b Qz453.
Import Qz731 Qz732 Qz733 Qz29b Qz71e.
Import Qz739 Qz73b Qz195 Qz3c2 Qz3cf.
Import Qz3e1 Qz73c Qz73d.
Import Qz73e Qz759.
Import Qz161.
Import Qz2d6 Qz75a Qz76d Qz397.
Import Qz852 Qz5f5 Qz5f1 Qz84c Qz847 Qz849 Qz84a.
Import Qz859 Qz85a Qz854 Qz85b Qz23 Qz846 Qz1f1 Qz1f0.
Import Qzc Qz1 Qze3 Qzb3 Qz5f6 Qz282 Qz1c7 Qz7f Qz27c Qz450.
Import Qz85c Qz85f Qz6eb Qz6e7 Qz51e.
Import Qzd4 Qzf Qz14c Qz14d Qz14a Qz6e1 Qz6ef Qz6ed Qz520 Qz8c Qz67 Qz85e.
Import words.

Import Qz868 Qz150 Qz10 Qzc Qz869 Qzb5 Qzb6.
Import Qz6f6 Qz6f5 Qz3b9 Qz3d2 Qz2ec Qz4b7 Qz3be Qz4ee Qzde Qz2c0 Qz3d1 Qz749.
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
Definition stack_check(m:Qz6ed.repair_memory) (scratch:word 64) ev rec tail:=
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
End Qz86a.

Module Qz86b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz81 Qz18 Qz2ac Qz705 Qz325 Qz704 Qz3d2 Qz3be Qz2ec Qzde Qzd3 Qzd4 Qz1 Qz706 Qz707 Qz711.
Open Scope N_scope.
Import Qz2b4 Qz4b7 Qzd2 Qz713.
Import Qz716 Qz6ff Qz3b9 Qz1c Qz492 Qz67 Qze3 Qz7.
Import Qz71a Qz2b2 Qz719 Qz378 Qz486 Qz149 Qz4e8 Qz8c Qz1 Qz42 Qz3e4 Qz17c Qz3de Qz2c2.
Import Qz71b Qz6f5 Qz86a.
Definition suspended_bank_check (m:Qz6ed.repair_memory) parent prev tail:=
let base:=load_table m parent 8 in let height:=w2n(load_table m parent 16) in
let cap:=w2n(load_table m parent 232) in let stop:=w2n base+32*cap in
stack_region_check parent prev tail base cap &&(height<?cap)&&(cap<=?1024)&&(stop<=?w2n parent) &&
((stop<=?w2n prev)||(w2n prev+104<=?w2n base)).
Lemma suspended_bank_exact {F}(s:state 64 F) parent prev tail:
suspended_bank_check(memory s)parent prev tail=true <->parent_result_bank s parent prev tail /\parent_push_fits s parent.
Proof.
unfold suspended_bank_check;rewrite !Bool.andb_true_iff,Bool.orb_true_iff,!N.leb_le,N.ltb_lt,stack_region_exact.
set(m:=memory s);set(base:=load_table m parent 8);set(sp:=load_table m parent 16);set(cap:=load_table m parent 232).
assert(B:gas_cell s parent 8=panSem.Word base)by apply loaded_word.
assert(H:gas_cell s parent 16=panSem.Word sp)by apply loaded_word.
assert(C:gas_cell s parent 232=panSem.Word cap)by apply loaded_word.
unfold parent_push_fits,cell_nat;rewrite H,C;cbn.
split.
- intros((((Bank & Room) & Limit) & Below) & Side);split;[exists base,sp,cap;auto 8|auto].
- intros((ptr & h & c & Ptr & Height & Capacity & Bank & Below & Side) & Room & Limit).
rewrite B in Ptr;injection Ptr as <-;rewrite H in Height;injection Height as <-;rewrite C in Capacity;injection Capacity as <-;auto 8.
Qed.
End Qz86b.

Module Qz86c.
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
Import Qz55 Qz1 Qz18 Qzd4 Qzd3 Qz149 Qz3d2 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz81 Qz5c Qz1cb.
Definition begin_generic:=function_body guestFn_generic_call.
Example begin_generic_shape:begin_generic=
Dec(strlit "empty") One (Var Global(strlit "evm_empty"))
(Seq clear_at_call (Dec(strlit "msg") One (gas_load(strlit "ev")112) depth_target)).
Proof. reflexivity. Qed.
End Qz86c.

Module Qz86d.
Import Base Classical.
Import words.
Import panSem.
Import Qzd4.
Open Scope N_scope.
Definition frame_field_word (m:word 64 ->word_lab 64)(p:word 64) i:=theWord(m(p+n2w i)%w).
Lemma frame_field_read {F}(s:state 64 F)p i:gas_cell s p i=panSem.Word(frame_field_word(memory s)p i).
Proof. unfold gas_cell,frame_field_word;destruct(memory s (p+n2w i)%w);reflexivity. Qed.
End Qz86d.

Module Qz86e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz701 Qz702 Qz185 Qz3 Qz5 Qz18 Qzde Qzd4 Qz6ff Qz190 Qz700 Qz480 Qz17d Qz9d Qz50 Qz4d Qz8c Qz67 Qz175 Qzd3 Qz3b9 Qz86d Qz173 Qz3d2 Qz2ec Qz149 Qz1a8 Qz68 Qz1 Qz81 Qz6f5 Qz71b Qz86b.
Open Scope N_scope.
Lemma operand_binding_preserves_bank {F}(s t:state 64 F) key f args ev cost:
operand_binding_price f=Some cost ->mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
binding_reaches s t key f args ->forall off,off=8 \/off=232 ->gas_cell t ev off=gas_cell s ev off.
Proof.
intros Check M Fm Ev (vs & b & ls & sh & rv & z & Args & Look & Run & ->) off Field.
assert(Room:w2n ev+280<=dimword 64) by(destruct Fm as(_ & Hi & _);change(w2n ev+280<=2965299200) in Hi;change(dimword 64) with 18446744073709551616;lia).
unfold operand_binding_price in Check;destruct(bool_decide(f=strlit "stack_pop")) eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP guest_table(strlit "stack_pop")=Some([],(function_body guestFn_stack_pop,Comb[One;One;One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s)) in *;destruct(gas_cell en ev 16)as[sp]eqn:S.
assert(R:eval en(frame_slot 16)=Some(ValWord sp)) by(apply(frame_slot_read en ev 16 sp Ev);[apply(scalar_frame_access en ev 16 M Fm);lia|exact S]).
destruct(stack_pop_frame en z ev sp rv Ev R Run)as(_ & _ & Other).
change(memory z(ev+n2w off)%w=memory en(ev+n2w off)%w).
apply (Other (ev+n2w off)%w);intro Eq;apply(f_equal w2n)in Eq;rewrite !Qz4a.frame_slot_offset in Eq by lia;lia.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
destruct(to_address_masked_writes (set_locals ls(dec_clock s)) z ev rv (proj1 M) Ev ltac:(lia) Run)as(_ & Mem).
change(memory z(ev+n2w off)%w=memory s(ev+n2w off)%w).
apply(Mem (ev+n2w off)%w);left;destruct Field as[->| ->];rewrite frame_address by lia;lia.
Qed.
Theorem scanned_parent_bank {F} fuel p root(start s t:state 64 F) ev prev older ret tail n:
scan_message_operands fuel p=(tail,n) ->mapped s ->frame_record ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->stack_in_bounds s ev ->parent_result_bank s ev prev older ->reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\
memory t=memory last /\FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\stack_in_bounds u ev /\parent_result_bank u ev prev older /\cell_nat u ev 16+n=cell_nat s ev 16 /\cell_nat u ev 232=cell_nat s ev 232.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Stack Bank Site E.
Ltac unchanged_bank_scan S st last:=injection S as <- <-;exists st,last;split;[assumption|split;[assumption|split;[reflexivity|split;[assumption|split;[assumption|split;[assumption|split;lia]]]]]].
- unchanged_bank_scan Scan s t.
- destruct p;try solve[unchanged_bank_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _ (DecCall _ _ ?name _ ?q)]=>set(f:=name) in *;set(rest:=q) in * end.
cbn [scan_message_operands] in Scan;destruct(operand_binding_price f) as[cost|] eqn:Price;[|unchanged_bank_scan Scan s t].
destruct(scan_message_operands k rest) as[q consumed] eqn:Next;injection Scan as <- <-.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & b & ls & rt & val & z & last & Args & Look & Call & Body & End).
pose proof(returned_continuation_reached _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call) as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u) in * end.
lazymatch type of Site with reached _ _ (DecCall ?key _ _ ?es _) _=>assert(Bind:binding_reaches s mid key f es) by(exists vs,b,ls,rt,val,z;auto) end.
destruct(operand_binding_height s mid _ f _ ev cost Price M Fm Ev Stack Bind) as(Em & Valid & H & Cap).
assert(Mid:mapped mid) by exact(mapped_preserved _ _ _ _ Call M).
assert(Bm:parent_result_bank mid ev prev older).
{ destruct Bank as(base & sp & cap & B & _ & C & Geo).
exists base,(frame_field_word(memory mid)ev 16),cap;split;[|split;[apply frame_field_read|split;[|exact Geo]]].
all:rewrite(operand_binding_preserves_bank s mid _ f _ ev cost Price M Fm Ev Bind) by auto;assumption. }
destruct(IH rest mid last q consumed Next Mid Fm Em Valid Bm At Body) as(u & finish & Path & R & Mem & Eu & Vu & Bu & Count & Same).
exists u,finish;split;[exact Path|split;[exact R|split;[rewrite End;exact Mem|split;[exact Eu|split;[exact Vu|split;[exact Bu|split;lia]]]]]].
Qed.
End Qz86e.

Module Qz86f.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz81 Qze1 Qz42 Qz318 Qz44a Qz4f9.
Import Qz31e Qz17a Qz3.
Import alignment.
Section WriterRegions.
Variable word_ok:exp 64->exp 64->bool.
Variable byte_ok:exp 64->exp 64->bool.
Variable called:prog 64->funname->bool.
Fixpoint site_writer_check (p:prog 64):bool:=match p with
|Store a e=>word_ok a e|StoreByte a e=>byte_ok a e
|Seq a b|If _ a b=>site_writer_check a &&site_writer_check b
|While _ b|Dec _ _ _ b=>site_writer_check b
|Call(Some(_,Some(_,(_,h)))) f _=>called p f &&site_writer_check h
|Call _ f _=>called p f
|DecCall _ _ f _ b=>called p f &&site_writer_check b
|_=>true end.
Context {F:Type} (root:prog 64)(start:state 64 F)(addr:word 64).
Hypothesis Root:site_writer_check root=true.
Hypothesis Calls:forall p s f args b ls rt,reached root start p s ->calls_here p f args ->
called p f=true ->Qz81.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Lemma writer_site_origin p s:reached root start p s ->site_writer_check p=true \/
exists b en,table_writes_separate b en addr /\reached b en p s.
Proof.
intro R;induction R as[|p s q u At IH Step];[left;exact Root|].
destruct IH as[Q|(b & en & Safe & Inside)];[|right;exists b,en;split;[exact Safe|eapply reached_child;eassumption]].
destruct Step;cbn [site_writer_check] in Q;repeat rewrite Bool.andb_true_iff in Q;try solve[left;intuition].
- destruct(negb _);left;tauto.
- assert(K:called (Call kind f args) f=true) by(destruct kind as[[dst [[tag [key h]]|]]|];cbn [site_writer_check] in Q;tauto || (apply Bool.andb_true_iff in Q;tauto)).
right;exists body,(set_locals ls(dec_clock s));split;[eapply Calls;[exact At|exact(conj eq_refl eq_refl)|exact K|eassumption]|apply reached_root].
- right;exists body,(set_locals ls(dec_clock s));split;[eapply Calls;[exact At|exact(conj eq_refl eq_refl)|tauto|eassumption]|apply reached_root].
Qed.
Theorem site_writer_footprint:
(forall a e s dst v,reached root start(Store a e)s ->word_ok a e=true ->eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words addr dst(flatten v)) ->
(forall a e s dst,reached root start(StoreByte a e)s ->byte_ok a e=true ->eval s a=Some(ValWord dst) ->addr<>byte_align dst) ->
table_writes_separate root start addr.
Proof.
intros Words Bytes;split.
- intros a e s dst v At;destruct(writer_site_origin _ _ At) as[Direct|(b & en & (Child & _) & Site)];[apply(Words _ _ _ _ _ At Direct)|apply(Child _ _ _ _ _ Site)].
- intros a e s dst At;destruct(writer_site_origin _ _ At) as[Direct|(b & en & (_ & Child) & Site)];[apply(Bytes _ _ _ _ At Direct)|apply(Child _ _ _ _ Site)].
Qed.
End WriterRegions.

Definition direct_writer_check word_ok byte_ok (called:funname->bool):=
site_writer_check word_ok byte_ok (fun _=>called).
Definition direct_writer_footprint {F} word_ok byte_ok (called:funname->bool):=
@site_writer_footprint word_ok byte_ok (fun _=>called) F.
End Qz86f.

Module Qz870.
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
Definition dispatch_frame_write(p:prog 64):=match p with
|Store(Op Add [Var Global key;Const i]) _=>bool_decide(key=strlit "ev") &&existsb(fun n=>bool_decide(i=n2w n))[48;56;80]
|_=>false end.
Example dispatch_frame_shapes:scalar_store_scope dispatch_frame_write dispatch_member FEMPTY dispatch_body=true.
Proof. vm_compute;reflexivity. Qed.
Example dispatch_frame_nested:forallb(excluded_entry dispatch_frame_write dispatch_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma dispatch_frame_offset a e:dispatch_frame_write(Store a e)=true ->
exists i,List.In i [48;56;80] /\a=Op Add [Var Global(strlit "ev");Const(n2w i)].
Proof.
intro Q;unfold dispatch_frame_write in Q;solve_mark_match Q.
apply Bool.andb_true_iff in Q as(Name & Off);apply bool_decide_spec in Name;subst.
apply existsb_exists in Off as(i & In & Eq);apply bool_decide_spec in Eq;subst;eauto.
Qed.
Definition dispatch_mutates f:=existsb(fun g=>bool_decide(f=g))
(List.map strlit ["charge_gas";"charge_state_gas";"compute_jumpdests";"ext_code_of";"get_pre_state_account";"is_account_alive";"memcpy";"warm_address"]).
Definition dispatch_readers:=Eval vm_compute in grow_preparation 12 (List.map strlit ["acct_is_empty";"alloc";"get_delegated_code_address";"is_warm_address";"u256_is_zero"]).
Definition dispatch_reader f:=existsb(fun g=>bool_decide(f=g))dispatch_readers.
Definition any_store(p:prog 64):=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Example dispatch_readers_closed:forallb(excluded_entry any_store dispatch_reader)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition dispatch_direct a e:=dispatch_message_write(Store a e)||dispatch_frame_write(Store a e).




Example dispatch_keeps_ev:keeps_key(strlit "ev")leaves_active dispatch_body=true.
Proof. vm_compute;reflexivity. Qed.
End Qz870.

Module Qz871.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz702 Qz1cc Qze1 Qze0 Qzfc Qz2c8 Qz17c Qz3e4 Qz82 Qz55 Qz5 Qz3 Qz81 Qz480 Qz17b Qz9e Qz4a Qzde Qz4d Qzd4 Qz86b Qz6f5.
Open Scope N_scope.
Import Qz173 Qz1cd Qzc Qz10 Qz1 Qz86c Qz86e Qz6ff Qz71b Qz3b9 Qz61c Qz175 Qz86f Qz870 Qz318 Qz44a Qz31e Qz17a Qz1c ProtectedGlobal Qz2b5 Qz17b Qz2b6 Qzf3 Qz18e Qz67 Qz2e9.
Import asm.
Import panLang.
Import Qz620 Qz31e Qz8c Qz86f.
Definition expansion_cost:=function_body guestFn_extend_memory_cost2.
Definition cost_readers:=Eval vm_compute in grow_preparation 12 [strlit "extend_memory_cost1"].
Definition cost_read:=member_name cost_readers.
Definition cost_slot (a e:exp 64):=match a with Op Add [Var Global k;Const w]=>bool_decide(k=strlit "ev")&&bool_decide(w=n2w 32)|_=>false end.
Lemma cost_slot_address a e:cost_slot a e=true ->a=gas_addr(strlit "ev")32.
Proof. intro Q;unfold cost_slot in Q;repeat first[discriminate Q|match type of Q with context[match ?x with _=>_ end]=>destruct x end].
apply andb_true_iff in Q as(K & W);apply bool_decide_spec in K,W;subst;reflexivity. Qed.
Example cost_readers_closed:forallb(excluded_entry any_store cost_read)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example expansion_cost_shape:
direct_writer_check cost_slot(fun _ _=>false)cost_read expansion_cost=true /\
scalar_store_scope any_store cost_read FEMPTY expansion_cost=true /\
keeps_key(strlit "ev")leaves_active expansion_cost=true.
Proof. vm_compute;auto. Qed.
End Qz871.

Module Qz872.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz702 Qz1cc Qze1 Qze0 Qzfc Qz2c8 Qz17c Qz3e4 Qz82 Qz55 Qz5 Qz3 Qz81 Qz480 Qz17b Qz9e Qz4a Qzde Qz4d Qzd4 Qz86b Qz6f5.
Open Scope N_scope.
Definition operand_suffix op:=fst(message_operands op).
Definition setup_prefix op:=started_prefix(operand_suffix op).
Import Qz871 Qze3 Qzf7 Qz1c7 Qz18 Qz173 Qz1cd Qzc Qz10 Qz1 Qz86c Qz86e Qz6ff Qz71b Qz3b9 Qz61c Qz175 Qz86f Qz870 Qz318 Qz44a Qz31e Qz17a Qz1c ProtectedGlobal Qz2b5 Qz17b Qz2b6 Qzf3 Qz18e Qz67 Qz2e9.
Definition setup_writers:=List.map strlit ["warm_address";"calculate_delegation_cost";"ext_code_of";"extend_memory"].
Definition setup_readers:=Eval vm_compute in grow_preparation 12 (List.map strlit ["is_warm_address";"add_sat";"sat_word";"calculate_message_call_gas"]).
Definition setup_reader:=member_name setup_readers.
Definition setup_call f:=setup_reader f ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2")||member_name setup_writers f.
Definition setup_checked op:=
direct_writer_check (slot_write [72;184])(fun _ _=>false)setup_call(setup_prefix op) &&
keeps_key(strlit "ev")leaves_active(setup_prefix op) &&checked_writes(setup_prefix op).


Example setup_reads_only:forallb(excluded_entry any_store setup_reader)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz872.

Module Qz873.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz318 Qz61c Qz621 Qz872 Qz5 Qz3 Qz81 Qz17a Qze1 Qz8c Qz1 Qz329 Qz31e.
Open Scope N_scope.

Inductive account_table_field:=block_reads | transaction_reads | transaction_code | warm_addresses.
Definition table_source field:=match field with
|block_reads=>(strlit "bs",72,strlit "addr")
|transaction_reads=>(strlit "ts",8,strlit "addr")
|transaction_code=>(strlit "ts",40,strlit "k")
|warm_addresses=>(strlit "ev",168,strlit "addr") end.
Definition table_arguments field:list(exp 64):=let '(owner,offset,key):=table_source field in
[gas_load owner offset;Var Local key;Const(n2w 1)].
Definition matches_table field (args:list(exp 64)):=let '(owner,offset,key):=table_source field in
match args with
|[panLang.Load One(Op Add[Var Global g;Const i]);Var Local k;Const v] =>
bool_decide(g=owner)&&bool_decide(i=n2w offset)&&bool_decide(k=key)&&bool_decide(v=n2w 1)
|_=>false end.
Definition table_argument_check args:=existsb(fun f=>matches_table f args)[block_reads;transaction_reads;transaction_code;warm_addresses].
Lemma matched_arguments field args:matches_table field args=true ->args=table_arguments field.
Proof.
unfold matches_table,table_arguments;destruct(table_source field)as[[owner off] key].
intro Good;solve_mark_match Good;rewrite !Bool.andb_true_iff in Good;destruct Good as(((A & B) & C) & D);
apply bool_decide_spec in A,B,C,D;subst;reflexivity.
Qed.
Definition unknown_table_call(p:prog 64):=match p with
| Call _ f args | DecCall _ _ f args _ =>bool_decide(f=strlit "htab_set") && negb(table_argument_check args)
| _=>false end.






Example prepare_table_syntax:
forallb(excluded_entry unknown_table_call dispatch_member)(functions guestAst)=true /\
excludes_site unknown_table_call dispatch_member dispatch_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma identified_table_call p args:unknown_table_call p=false ->calls_here p(strlit "htab_set")args ->
exists field,args=table_arguments field.
Proof.
intros Check Here;destruct p;cbn[calls_here]in Here;try contradiction;
destruct Here as[-> ->];change(negb(table_argument_check args)=false)in Check;
apply Bool.negb_false_iff in Check;unfold table_argument_check in Check;
apply existsb_exists in Check as(field & _ & Same);exists field;exact(matched_arguments _ _ Same).
Qed.


Theorem prepare_table_call {F}(s u:state 64 F) p args:
code s=guest_table ->reached dispatch_body s p u ->
calls_here p(strlit "htab_set")args ->exists field,args=table_arguments field.
Proof.
intros Code At Call;apply(identified_table_call p args);[|exact Call].
exact(excluded_reach _ _ (proj1 prepare_table_syntax) _ _ _ _ Code (proj2 prepare_table_syntax) At).
Qed.
End Qz873.

Module Qz874.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz873 Qz8c Qz1af Qz3dc Qzd4 Qz5 Qz1 Qz81 Qz3 Qz86d Qz16d.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Definition field_table_entry {F}(en:state 64 F) field holder tab key:=
let '(global,offset,_) :=table_source field in
FLOOKUP(globals en)global=Some(ValWord holder) /\
memaddrs en(holder+n2w offset)%w /\gas_cell en holder offset=panSem.Word tab /\
has_word en(strlit "t")tab /\has_word en(strlit "key")key /\has_word en(strlit "value")(n2w 1).

Lemma table_field_loaded {F}(s:state 64 F) global off v:
eval s(gas_load global off)=Some v ->
exists h tab,FLOOKUP(globals s)global=Some(ValWord h) /\memaddrs s(h+n2w off)%w /\gas_cell s h off=panSem.Word tab /\v=ValWord tab.
Proof.
intro Read.
assert(H:exists h,FLOOKUP(globals s)global=Some(ValWord h)).
{ unfold gas_load,gas_addr in Read;cbn[eval extra.OPT_MMAP]in Read;
destruct(FLOOKUP(globals s)global)as[[[h]| | ]|]eqn:G;try discriminate Read;eexists;reflexivity. }
destruct H as(h & G);pose proof(gas_address_eval s global h off G)as Addr.
destruct(classical_dec(memaddrs s(h+n2w off)%w))as[Accessible|Out].
2:{ unfold gas_load in Read;rewrite(inaccessible_slot s _ _ Addr Out)in Read;discriminate. }
destruct(memory s(h+n2w off)%w)as[tab]eqn:T.
pose proof(read_stored_scalar s _ _ _ Addr Accessible T)as V.
change(eval s(gas_load global off)=Some(ValWord tab))in V;rewrite Read in V;injection V as ->.
exists h,tab;auto 8.
Qed.

Theorem account_setter_entry {F}(s:state 64 F) field b ls rt:
code s=guest_table ->Qz81.entry_call s(strlit "htab_set")(table_arguments field)b ls rt ->
b=function_body guestFn_htab_set /\exists holder tab key,field_table_entry(set_locals ls(dec_clock s))field holder tab key /\
let '(_,_,name):=table_source field in has_word s name key.
Proof.
intros Code (vs & Args & Look & _).
unfold table_arguments in Args;unfold field_table_entry;destruct(table_source field)as[[g off] name].
change(extra.OPT_MMAP(eval s)[gas_load g off;Var Local name;Const(n2w 1)]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;destruct(eval s(gas_load g off))as[v|]eqn:V;[|discriminate Args].
destruct(table_field_loaded s g off v V)as(h & tab & G & Dom & Cell & ->).
change(eval s(Var Local name))with(FLOOKUP(locals s)name)in Args.
destruct(FLOOKUP(locals s)name)as[key|]eqn:K;[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite Code,Fn in Look.
destruct(_ && _)%bool eqn:Check in Look;[|discriminate Look].
injection Look as <- <- <-.
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? ? ? ? T More];subst;inversion More as[|? ? ? ? KeyType Tail];subst.
destruct key as[[key]| |];try discriminate KeyType.
split;[reflexivity|exists h,tab,key;repeat split;assumption ||reflexivity].
Qed.
End Qz874.

Module Qz875.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz81 Qz17c Qz61c Qz5ff ProtectedGlobal.
Open Scope N_scope.
Definition incorporation_functions:=Eval vm_compute in
grow_preparation 24 [strlit "incorporate_tx_into_block"].
End Qz875.

Module Qz876.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz318 Qz6ad Qz5ff Qz32a.
Section Dominance.
Variables cut target:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint before_cut (p:prog 64):bool := cut p || (negb(target p) &&
match p with
|Seq a b|If _ a b=>before_cut a && before_cut b
|While _ b|Dec _ _ _ b=>before_cut b
|DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>allowed f && before_cut b
|Call _ f _=>allowed f|_=>true end).
Definition cut_entry (item:funname*(list(varname*shape)*(prog 64*shape))):=
negb(allowed(fst item)) ||before_cut(fst(snd(snd item))).
Hypothesis closed:forallb cut_entry(functions guestAst)=true.
Lemma cut_lookup fs f ps q sh:
forallb cut_entry fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(q,sh)) ->
allowed f=true ->before_cut q=true.
Proof.
intros T D A.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[v|]eqn:E;[|discriminate D];injection D as ->.
apply ALOOKUP_In,List.in_rev in E;rewrite forallb_forall in T;specialize(T _ E).
unfold cut_entry in T;cbn [fst snd]in T;rewrite A in T;exact T.
Qed.
Local Opaque guestAst.
Local Transparent guest_table.
Lemma called_before_cut {F}(s:state 64 F) f args b ls rt:
code s=guest_table -> Qz81.entry_call s f args b ls rt ->allowed f=true ->before_cut b=true.
Proof.
intros C (vs & _ & L & _) A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP guest_table f)as[[ps [q sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
unfold guest_table in D;exact(cut_lookup (functions guestAst) f ps q sh closed D A).
Qed.
Lemma before_cut_step {F} p (s:state 64 F) q t:code s=guest_table -> child_run p s q t ->
cut p=false ->before_cut p=true -> before_cut q=true.
Proof.
intros C Step Off H;destruct Step;try exact H;cbn [before_cut]in H;rewrite Off in H;
apply andb_true_iff in H as[_ H];try exact H.
- apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;destruct(negb _);tauto.
- eapply called_before_cut;[exact C|eassumption|].
destruct kind as [[dst [[tag [k h]]|]]|];try exact H;apply andb_true_iff in H;tauto.
- eapply called_before_cut;[exact C|eassumption|];apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;tauto.
- apply andb_true_iff in H;tauto.
Qed.
Theorem reached_cut {F} root(start:state 64 F)p s:
code start=guest_table ->before_cut root=true ->before_cut p=false ->reached root start p s ->
exists q u,cut q=true /\reached root start q u /\reached q u p s.
Proof.
intros C Init Bad At.
assert(All:forall q u,reached root start q u ->before_cut q=true \/
exists b v,cut b=true /\reached root start b v /\ reached b v q u).
{ intros q u Visit;induction Visit as[|a x b v Prefix IH Edge];[left;exact Init|].
destruct IH as[Safe|(cmd & en & K & From & Path)].
- destruct(cut a)eqn:K;[right;exists a,x;split;[exact K|split;[exact Prefix|eapply reached_child;[apply reached_root|exact Edge]]]|].
left;exact(before_cut_step _ _ _ _ (path_code _ _ C _ _ Prefix) Edge K Safe).
- right;exists cmd,en;split;[exact K|split;[exact From|eapply reached_child;eassumption]]. }
destruct(All _ _ At)as[Q|Passed];[congruence|exact Passed].
Qed.
End Dominance.

Definition tail_marker (p:prog 64):bool:=match p with
|Seq Skip (Dec k _ _ (Dec n _ _ _))=>bool_decide(k=strlit "txs") && bool_decide(n=strlit "ntx")
|_=>false end.
Definition system_packet_site (p:prog 64):bool:=match p with
|Seq (Call _ f _) _=>bool_decide(f=strlit "incorporate_tx_into_block")
|_=>false end.
Definition outside_names (bad:list mlstring) f:=negb(existsb(fun n=>bool_decide(f=n))bad).
Definition safe_before_init:=outside_names(map strlit
["execute_block";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example unique_initialized_tail:guest_sites tail_marker Qz1e.entry_call=[initialized_attempt_tail].
Proof. vm_compute;reflexivity. Qed.
Example system_tail_dominance_checked:
forallb(cut_entry tail_marker system_packet_site safe_before_init)(functions guestAst)=true /\
before_cut tail_marker system_packet_site safe_before_init Qz1e.entry_call=true /\
before_cut tail_marker system_packet_site safe_before_init system_incorporate_then_mark=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz876.

Module Qz877.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1e Qz3 Qz5 Qz81 Qz18 Qz6ac Qz6ab Qz3ad Qze0 Qz320 Qz6aa Qz5ba Qz4f Qz159 Qz3ab Qz55 Qz17c Qz2f2 Qze1 Qz329 Qz2ac Qza1 Qz1c6 Qz609 Qz67.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_key_alloc:=match Qz6aa.journal_tail with Seq _ q=>q|_=>Skip end.
Definition starts_key_alloc (p:prog 64):=match p with Seq a _=>sk_alloc_mark a|_=>false end.
Example initializer_to_key:
prefix_target starts_key_alloc [] (function_body guestFn_state_init)=Some Qz6aa.journal_tail.
Proof. vm_compute;reflexivity. Qed.

Theorem returned_initializer_key_floor {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start(function_body guestFn_state_init)s ->
evaluate(function_body guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists buf,FLOOKUP(globals t)(strlit "sk_buf")=Some(ValWord buf) /\
allocated_through(w2n buf+64)(globals t).
Proof.
intros M Base Site Run.
destruct(checked_prefix_path _ _ _ _ initializer_to_key _ _ _ _ _ Site Run)
as(u & last & Path & At & _ & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(final & E & Eq).
rewrite Run in E;injection E as <-;pose proof(f_equal snd Eq)as G;change(globals t=globals last)in G;rewrite G.
assert(Here:reached Qz1e.entry_call start sk_alloc u)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(source_selected_heap sk_alloc_mark (proj1 sk_alloc_heap_observer)(proj2 sk_alloc_heap_observer)
eq_refl eq_refl eq_refl start u sk_alloc M Base (buffer_alloc_selected _ _) Here)
as(hp & H & _ & Lim & _).
change(evaluate(Seq sk_alloc after_key_alloc,u)=(Some(panSem.Return ret),last))in Body.
destruct(returning_sequence sk_alloc after_key_alloc u last ret eq_refl Body)as(mid & A & Tail).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M At).
pose proof(mapped_preserved _ _ _ _ A Mu)as Mm.
pose proof(proj1 Mu)as C.
unfold sk_alloc,buffer_alloc in A;rewrite evaluate_eqn in A;cbn [evaluate_body eval extra.OPT_MMAP option.OPTION_BIND] in A.
destruct(lookup_code(code u)(strlit "alloc")[ValWord(n2w 64)]) as[[p [ls rt]]|] eqn:L;[|discriminate A].
destruct(clock u=?0);[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(p,set_locals ls(dec_clock u))) as[[r|]fin] eqn:Allocate;[destruct r|];try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(heap_alloc_return st fin (n2w 64) v C eq_refl Allocate)
as(buf & AtHeap & Room & Bound & -> & Mem & Globals)end.
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord buf))in AtHeap;rewrite H in AtHeap;injection AtHeap as <-.
exists hp;split.
- change(FLOOKUP(globals last)sk_key=Some(ValWord hp));rewrite(run_keeps_key _ _ sk_alloc_callees (after_key_alloc,set_global sk_key (ValWord hp)(set_locals(locals u)fin)) (proj1 Mm) (eq_refl:keeps_key sk_key Qz3ad.writer_family after_key_alloc=true) _ _ Tail).
change(FLOOKUP(globals fin |+ (sk_key,ValWord hp))sk_key=Some(ValWord hp));rewrite FLOOKUP_UPDATE;reflexivity.
- refine(table_run_floor _ _ after_key_alloc _ _ eq_refl Mm _ Tail (or_intror(ex_intro _ ret eq_refl))).
exists(heap_next hp(n2w 64));split.
+ change(FLOOKUP(globals fin |+ (sk_key,ValWord hp))(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 64))));rewrite FLOOKUP_UPDATE,Globals,FLOOKUP_UPDATE;reflexivity.
+ exact(conj(Room Lim)Bound).
Qed.
End Qz877.

Module Qz878.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz67 Qze0 Qz81 Qz4d.
Definition witness_split:=function_body guestFn_ssz_split_var_list.
Definition nonempty_witness:=match witness_split with Seq _ q=>q|_=>panLang.Skip end.
Definition count_binding:=match nonempty_witness with Seq _ (Dec _ _ _ (Seq _ b))=>b|_=>panLang.Skip end.
Definition count_body:=match count_binding with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition count_read:=match count_binding with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition count_mark(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "count")|_=>false end.
Definition split_return(p:prog 64):=match p with panLang.Return _=>true|_=>false end.
Definition result_pair:=panLang.RStruct[Var Local(strlit "arr");Var Local(strlit "count")]:exp 64.
Definition count_below bound (ret:panSem.v 64):=exists a c,ret=panSem.RStruct[a;ValWord c] /\w2n c<bound.
Definition offset_binding:=match nonempty_witness with Seq _ q=>q|_=>panLang.Skip end.
Definition offset_mark(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "first")|_=>false end.
Definition offset_read:=match offset_binding with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Definition offset_tail:=match offset_binding with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition decoded_count_bound limit:=forall F(s:state 64 F) v,eval s offset_read=Some v ->
exists w,v=ValWord w /\w2n(word_lsr w 2)<limit.
Lemma nonempty_count_below {F}(s t:state 64 F) ret limit:decoded_count_bound limit ->
evaluate(nonempty_witness,s)=(Some(panSem.Return ret),t) -> count_below limit ret.
Proof.
intros Limit E;assert(P0:prefix_target offset_mark [] nonempty_witness=Some offset_binding) by reflexivity.
destruct(checked_prefix _ _ _ _ P0 _ _ _ _ _ (reached_root _ _) E) as(q & fin0 & _ & _ & Enter).
destruct(returned_decl (strlit "first") One offset_read offset_tail q fin0 ret Enter) as(raw & last0 & Raw & Tail & _).
destruct(Limit F q raw Raw) as(first & -> & Small).
assert(P:prefix_target count_mark [strlit "first"] offset_tail=Some count_binding) by reflexivity.
destruct(checked_prefix _ _ _ _ P _ _ _ _ _ (reached_root _ _) Tail) as(b & fin & _ & Kept & Dec).
assert(Fst:has_word b(strlit "first")first) by(unfold has_word;rewrite(Kept _ (or_introl eq_refl));apply bind_same).
destruct(returned_decl (strlit "count") One count_read count_body b fin ret Dec) as(value & z & Read & Body & _).
cbn [count_read count_binding nonempty_witness witness_split function_body guestFn_ssz_split_var_list body eval] in Read;rewrite Fst in Read;injection Read as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in Body end.
assert(Q:prefix_target split_return [strlit "count"] count_body=Some(panLang.Return result_pair)) by reflexivity.
destruct(checked_prefix _ _ _ _ Q _ _ _ _ _ (reached_root _ _) Body) as(u & last & _ & Slots & Last).
assert(Count:FLOOKUP(locals u)(strlit "count")=Some(ValWord(word_lsr first 2))) by(rewrite(Slots _ (or_introl eq_refl));apply bind_same).
rewrite evaluate_eqn in Last;cbn [evaluate_body] in Last.
cbn [result_pair eval extra.OPT_MMAP option_map] in Last;destruct(FLOOKUP(locals u)(strlit "arr")) as[a|];[|discriminate Last].
rewrite Count in Last;cbn [option.OPTION_BIND] in Last;destruct(_<=?_) in Last;[injection Last as <- _|discriminate].
exists a,(word_lsr first 2);auto.
Qed.
Theorem witness_split_count_below {F}(s t:state 64 F) ret limit:0<limit ->decoded_count_bound limit ->
evaluate(witness_split,s)=(Some(panSem.Return ret),t) -> count_below limit ret.
Proof.
intros Pos Bound E;change(evaluate(Seq (If(Cmp Equal(Var Local(strlit "len"))(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip) nonempty_witness,s)=(Some(panSem.Return ret),t)) in E.
rewrite(evaluate_eqn(Seq _ _)) in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s(Cmp Equal(Var Local(strlit "len"))(panLang.Const(n2w 0)))) as[[[w]| | ]|];try discriminate E.
destruct(negb _);[|rewrite(evaluate_eqn panLang.Skip) in E;apply(nonempty_count_below _ _ _ _ Bound E)].
rewrite evaluate_eqn in E;cbn [evaluate_body eval extra.OPT_MMAP option_map option.OPTION_BIND] in E;destruct(_<=?_) in E;[injection E as <- _|discriminate].
exists(ValWord(n2w 0)),(n2w 0);split;[reflexivity|exact Pos].
Qed.
Import Qz78a.
Lemma witness_offset_count_bound:decoded_count_bound (2^30).
Proof.
intros F s v E;destruct(installed_split_first F s v E) as(w & -> & Small).
exists w;split;[reflexivity|rewrite w2n_lsr;change(w2n w/4<1073741824);change(w2n w<4294967296) in Small;lia].
Qed.
End Qz878.

Module Qz879.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz67 Qze0 Qz81 Qz4d.
Definition return_site (p:prog 64):=match p with panLang.Return _=>true|_=>false end.
Definition bytes_validation:=match function_body guestFn_decode_bytes_list with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma bytes_validation_returns_split {F}(s t:state 64 F) value ret:
FLOOKUP(locals s)(strlit "r")=Some value ->
evaluate(bytes_validation,s)=(Some(panSem.Return ret),t) ->ret=value.
Proof.
intros R E.
assert(P:prefix_target return_site [strlit "r"] bytes_validation=Some(panLang.Return(Var Local(strlit "r")))) by reflexivity.
destruct(checked_prefix _ _ _ _ P bytes_validation s s t ret (reached_root _ _) E) as(b & last & _ & Slots & Run).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite(Slots _ (or_introl eq_refl)),R in Run;destruct(_<=?_) in Run;congruence.
Qed.
Lemma resolved_split_body f ps body sh (vs:list(panSem.v 64)) p ls rt :
FLOOKUP guest_table f=Some(ps,(body,sh)) ->lookup_code guest_table f vs=Some(p,(ls,rt)) ->p=body.
Proof. intros D L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;congruence. Qed.
Lemma bytes_list_split_result {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
exists entry z:state 64 F,code entry=guest_table /\evaluate(function_body guestFn_ssz_split_var_list,entry)=(Some(panSem.Return ret),z).
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & b & ls & rt & val & z & last & Args & Look & Call & Tail & _).
assert(Fn:FLOOKUP guest_table(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(function_body guestFn_ssz_split_var_list,Comb[One;One]))) by(vm_compute;reflexivity).
rewrite C in Look;pose proof(resolved_split_body _ _ _ _ _ _ _ _ Fn Look) as Eq;subst b.
lazymatch type of Tail with evaluate(_,?bound)=_=>assert(V:FLOOKUP(locals bound)(strlit "r")=Some val) by(cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(bytes_validation_returns_split bound last val ret V Tail) as -> end.
exists(set_locals ls(dec_clock s)),z;split;[exact C|exact Call].
Qed.
Import Qz878.
Theorem decoded_witness_row_count {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
exists a n,ret=panSem.RStruct[a;ValWord(n2w n)] /\n<1073741824.
Proof.
intros C E;destruct(bytes_list_split_result s t ret C E) as(entry & z & _ & Split).
destruct(witness_split_count_below entry z ret (2^30) eq_refl witness_offset_count_bound Split) as(a & c & -> & Small).
exists a,(w2n c);rewrite n2w_w2n;auto.
Qed.
End Qz879.

Module Qz87a.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz27e Qz27c Qz5e Qzc Qz80 Qz34 Qz31 Qz20.
Import Qz69a.
Import Parameters SourceSemantics.
Import Qz2 Qzb Qz18 Qz27 Qz21 Qz26 Qz28 Qz16 Qz24 Qz40 Qz41 Qz38 Qz7f Qz42 Qz1c.
Import Qz10 Qz69b Qz4a.
Import Qz69c Qz7dd Qz7de Qzb5 Qz203 Qzcb Qz7da.
Import Qz879.
Import Qzd4 Qz1c4 Qz1c5 Qz81 Qz34.
Definition witness_database_args off:=[header_load(strlit "si")off;header_load(strlit "si")(off+8)].


Import Qze6.
Definition database_call_site key:=match find_binding key(function_body guestFn_run_attempt) with Some b=>b|None=>panLang.Skip end.
End Qz87a.

Module Qz87b.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition database_fill:=Dec(strlit "i") One(panLang.Const(n2w 0))(Seq row_loop(panLang.Return(Var Local(strlit "t")))).
Lemma database_fill_shape:db_tail=DecCall(strlit "t")One(strlit "htab_new")[panLang.Const(n2w 32);Var Local(strlit "cap")] database_fill.
Proof. reflexivity. Qed.
Theorem returned_database_fill {F}(s t:state 64 F)tab keys nodes order cap total base st pad out a ret:
mapped s ->node_database_index s tab keys nodes order cap 0 ->
has_word s(strlit "n")total ->has_word s(strlit "t")tab ->has_word s(strlit "slice_arr")base ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
2*w2n total+2<=cap ->cap<dimword 64 ->
evaluate(database_fill,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ memory t a=memory s a /\node_database_index t tab keys nodes order cap(w2n total).
Proof.
intros M Idx Nn T Base St Pad Out As Ap S P O Lo Room Cap Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & z & [= <-] & SeqRun & ->).
set(b:=set_var(strlit "i")(ValWord(n2w 0))s) in *.
rewrite evaluate_eqn in SeqRun;cbn [evaluate_body] in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(row_loop,b)) as[[r|]u] eqn:Loop in SeqRun.
{ injection SeqRun as -> _;exact(False_rect _ (byte_flow_sound row_loop eq_refl _ _ _ Loop)). }
assert(Slot:forall k w,k<>strlit "i" ->has_word s k w ->has_word b k w).
{ unfold has_word,b;cbn [set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Tb:has_word b(strlit "t")tab) by(apply Slot;[discriminate|exact T]).
destruct(database_rows_frame b u tab keys nodes order cap total base st pad out a M Idx
ltac:(unfold has_word,b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)
(Slot (strlit "n") total ltac:(discriminate) Nn) Tb (Slot (strlit "slice_arr") base ltac:(discriminate) Base) St Pad Out As Ap S P O Lo Room Cap Loop) as(Mem & Final).
pose proof(framed_sound(strlit "t") row_loop eq_refl b u None Loop Logic.I) as Fixed.
rewrite evaluate_eqn in SeqRun;cbn [evaluate_body eval] in SeqRun;rewrite Fixed,Tb in SeqRun.
destruct(_<=?_) in SeqRun;[|discriminate];injection SeqRun as <- <-.
split;[reflexivity|];split;[exact Mem|].
apply(database_index_below_write u _ tab keys nodes order cap(w2n total) Final);reflexivity.
Qed.
End Qz87b.

Module Qz87c.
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
Import Qz3 Qz1 Qz5 Qz150.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz20 Qz31.
Lemma capacity_test_value {F}(s:state 64 F) n cap:
has_word s(strlit "n")(n2w n) ->has_word s(strlit "cap")cap ->
2*n+2<dimword 64 ->
eval s db_test=Some(ValWord(if w2n cap <? 2*n+2 then n2w 1 else n2w 0)).
Proof.
intros N C Fit;cbn [db_test db_capacity function_body guestFn_nodedb_build body eval extra.OPT_MMAP];rewrite C,N.
change(Some(@ValWord 64 (if word_cmp Lower cap ((n2w 2*n2w n)+(n2w 2+n2w 0))%w then n2w 1 else n2w 0))=Some(ValWord(if w2n cap <? 2*n+2 then n2w 1 else n2w 0))).
cbn [word_cmp];try rewrite(proj1 WORD_ADD_0);try rewrite word_mul_n2w,word_add_n2w;rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit.
destruct(w2n cap <? 2*n+2);reflexivity.
Qed.
Theorem database_capacity_range {F}(s t:state 64 F)n cap ceiling:has_word s(strlit "n")(n2w n) ->
has_word s(strlit "cap")cap ->2*n+2<dimword 64 ->w2n cap<=ceiling ->2*(2*n+2)<=ceiling ->evaluate(db_capacity,s)=(None,t) ->
exists final,has_word t(strlit "cap")final /\2*n+2<=w2n final<=ceiling /\has_word t(strlit "n")(n2w n).
Proof.
intros Len Cap Fit Hi Max;remember(clock s) as fuel;revert s cap Heqfuel Len Cap Hi;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s cap -> Len Cap Hi Run;change(evaluate(While db_test(double_local(strlit "cap")),s)=(None,t)) in Run.
rewrite(evaluate_eqn(While _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(capacity_test_value s n cap Len Cap Fit) in Run.
destruct(N.ltb_spec (w2n cap)(2*n+2)) as[Small|Room].
- cbn [ValWord] in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z;[discriminate Run|apply N.eqb_neq in Z].
rewrite(doubling_step (dec_clock s)(strlit "cap")cap Cap) in Run.
eapply(IH (clock s-1) ltac:(lia) (set_var(strlit "cap")(ValWord(word_lsl cap 1))(dec_clock s)) (word_lsl cap 1) eq_refl);[apply bind_other;[discriminate|exact Len]|apply bind_same| |exact Run].
change(w2n(n2w(w2n cap*2):word 64)<=ceiling);rewrite w2n_n2w;apply N.le_trans with(w2n cap*2);[apply N.Div0.mod_le|lia].
- injection Run as <-;exists cap;auto.
Qed.
End Qz87c.

Module Qz87d.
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
Import Qz3 Qz1 Qz5 Qz67 Qzc Qz10 Qz157 Qz169 Qz167 Qz18 Qz80 Qz12f Qz14a Qzd4 Qz8c.
Import Qz54b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz159 Qz154 Qz4a Qz4f Qz50 Qz51 Qz4d Qz8f Qz8c Qz40 Qz5 Qz3 Qz156 Qz152 Qz68 Qz150 Qz1c Qzde Qz16a Qz86 Qz9d.
Import Qz155 Qz9e Qz169 Qz16b Qz16c.
Import Qz16d.
Import Qz17e Qz183.
Import Qz14e Qz153.
Import Qz184 Qz186.
Import Qz187 Qz188.
Import Qz19.

Import Qz512 Qz505 Qz528.
Import Qz52c Qz531.
Import Qz527 Qz151 Qz51e.
Import Qz54c Qz54d Qz54e.
Import Qz54f.
Import Qz52d Qz550.
Import Qz551 Qz530 Qz513 Qz50f Qz514 Qz189.
Import Qz552 Qz55f Qz554 Qz556 Qz560 Qz558 Qz559.
Import alignment.
Import Parameters.
Import Qz56c.

Import Qz573 Qz572 Qz549 Qz56f Qz182 Qz32 Qz53d Qz18a Qz2d.
Import Qz582 Qz581 Qz58a Qz17f Qz18c Qz54 Qz590.
Import Qz591 Qz524 Qz14b Qz166 Qz153 Qz53c.
Import Qz54a.
Import Qz5ae Qz5a4.
Import Qz5ad.
Import Qz54b Qz158 Qz5b0 Qz515 Qz5b2 Qz5af Qz5b6 Qz5b7 Qz4a.
Import Qz159 Qz184 Qz4f Qzd4.
Import Qz7 Qz416 Qz694 Qz695 Qz9d Qz698 Qz378 Qz418 Qz414 Qz41a Qz38c.
Import Qz699 Qz8f Qz34.
Import Parameters.
Import Qz50e Qz50d Qz87c Qz31 Qz20 Qz6a1.
Lemma witness_capacity_falls_through {F}(s t:state 64 F)n:
has_word s(strlit "n")(n2w n) ->has_word s(strlit "cap")(n2w 4) ->n<1073741824 ->
evaluate(db_capacity,s)=(None,t) ->
exists cap,has_word t(strlit "cap")(n2w cap) /\2*n+2<=cap<=4294967296 /\has_word t(strlit "n")(n2w n).
Proof.
intros N C Limit E;destruct(database_capacity_range s t n (n2w 4) 4294967296 N C
ltac:(change(2*n+2<18446744073709551616);lia) ltac:(change(4<=4294967296);lia) ltac:(lia) E) as(w & Out & Bounds & Len).
exists(w2n w);rewrite n2w_w2n;auto.
Qed.
Theorem new_witness_database {F}(s t:state 64 F)tab n cap ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
has_word s(strlit "key_len")(n2w 32) ->has_word s(strlit "cap")(n2w cap) ->2*n+2<=cap<=4294967296 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\(exists keys nodes order,node_database_index t tab keys nodes order cap 0) /\
forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M H (Low & High) Al Key Cap Bounds E.
destruct(constructor_insert_layout s t tab 32 32 cap ret M H Low High Al Key Cap ltac:(lia)
ltac:(change((cap+1)*32<18446744073709551616);lia) eq_refl ltac:(lia)
ltac:(change((cap+1)*32<18446744073709551616);lia) E) as(-> & keys & nodes & order & Lay & Header & Empty).
split;[reflexivity|];split;[exists keys,nodes,order;left;split;[reflexivity|exact(conj Empty(conj Lay Header))]|exact(constructor_heap_prefix s t tab _ M H High E)].
Qed.
End Qz87d.

Module Qz87e.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz87b Qz87d Qz69a Qz67 Qz159 Qz4f Qz4a Qz34 Qz2b5 Qz86 Qz5 Qz1c Qz150.
Theorem returned_database_tail {F}(s t:state 64 F)tab cap total base st pad out a ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
has_word s(strlit "cap")(n2w cap) ->has_word s(strlit "n")total ->has_word s(strlit "slice_arr")base ->
2*w2n total+2<=cap<=4294967296 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
evaluate(db_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ memory t a=memory s a /\ exists keys nodes order,node_database_index t tab keys nodes order cap(w2n total).
Proof.
intros M Hp Range Al Cp Nn Base Bounds St Pad Out As Ap S P O Lo Run.
rewrite database_fill_shape in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(vs & pc & ls & rt & v & mid & z & Args & Look & Call & Fill & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Cp in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite(proj1 M),Fn in Look. destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT. subst pc ls rt.
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry) in * end.
destruct(new_witness_database en mid tab (w2n total) cap v M Hp Range Al eq_refl eq_refl Bounds Call)
as(-> & (keys & nodes & order & Index) & Old).
set(b:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid)) in *.
assert(Mid:mapped mid) by(exact(mapped_preserved _ _ _ _ Call M)).
assert(IndexB:node_database_index b tab keys nodes order cap 0) by(apply(database_index_below_write mid b tab keys nodes order cap 0 Index);reflexivity).
assert(Slot:forall k w,k<>strlit "t" ->has_word s k w ->has_word b k w).
{ unfold has_word,b;cbn [set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(G:forall k,call_global_check k (preserves_key k 6)(function_body guestFn_htab_new)=true ->
FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k K;exact(full_globals_sound k _ (preserves_key_sound k 6) _ K en mid _ (proj1 M) Call). }
destruct(returned_database_fill b z tab keys nodes order cap total base st pad out a ret Mid IndexB
(Slot (strlit "n") total ltac:(discriminate) Nn) ltac:(unfold has_word,b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)
(Slot (strlit "slice_arr") base ltac:(discriminate) Base)
ltac:(rewrite(G (strlit "keccak_st") eq_refl);exact St)
ltac:(rewrite(G (strlit "keccak_pad") eq_refl);exact Pad)
ltac:(rewrite(G (strlit "mpt_hash_scratch") eq_refl);exact Out) As Ap S P O Lo (proj1 Bounds)
ltac:(change(cap<18446744073709551616);lia) Fill) as(Value & Saved & Final).
split;[exact Value|];split;[exact(eq_trans Saved(Old a Lo))|].
exists keys,nodes,order;apply(database_index_below_write z _ tab keys nodes order cap(w2n total) Final);reflexivity.
Qed.
End Qz87e.

Module Qz87f.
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
Import Qz5 Qz3 Qz1 Qz18 Qz694 Qz699 Qz69c Qz31 Qz5f3 Qz6a0 Qz42 Qz4d.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz87b Qz87d Qz69a Qz67 Qz159 Qz4f Qz4a Qz34 Qz2b5 Qz86 Qz5 Qz1c Qz150.
Import Qz87e Qz20 Qz1c6 Qz55.
Theorem returned_witness_database {F}(s t:state 64 F)tab n base st pad out a ret:
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab<=w2n heap_limit ->w2n tab mod 8=0 ->
has_word s(strlit "n")(n2w n) ->n<1073741824 ->has_word s(strlit "slice_arr")base ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->w2n a+8<=w2n tab ->
evaluate(function_body guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ memory t a=memory s a /\ exists cap keys nodes order,
2*n+2<=cap<=4294967296 /\ node_database_index t tab keys nodes order cap n.
Proof.
intros M Hp Range Al Nn Small Base St Pad Out As Ap S P O Lo Run.
change(evaluate(Dec(strlit "cap") One(panLang.Const(n2w 4))(Seq db_capacity db_tail),s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & z & [= <-] & Body & ->).
set(b:=set_var(strlit "cap")(ValWord(n2w 4))s) in *.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(db_capacity,b)) as[[r|]mid] eqn:Loop in Body.
{ injection Body as -> _;exact(False_rect _ (byte_flow_sound db_capacity eq_refl _ _ _ Loop)). }
rename Body into Tail.
assert(Slot:forall k w,k<>strlit "cap" ->has_word s k w ->has_word b k w).
{ unfold has_word,b;cbn [set_var set_locals locals];intros k w Ne H;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(witness_capacity_falls_through b mid n (Slot (strlit "n") _ ltac:(discriminate) Nn)
ltac:(unfold has_word,b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Small Loop) as(cap & Cp & Bounds & Count).
pose proof(read_only_sound(fun _=>false) (fun f H=>False_rect _ ltac:(discriminate H)) db_capacity eq_refl b mid None (proj1 M) Loop) as Data.
pose proof(f_equal fst Data) as Mem;change(memory mid=memory s) in Mem.
pose proof(f_equal snd Data) as G;change(globals mid=globals s) in G.
assert(Size:w2n(n2w n:word 64)=n) by(rewrite w2n_n2w,N.mod_small by(change(n<18446744073709551616);lia);reflexivity).
destruct(returned_database_tail mid z tab cap (n2w n) base st pad out a ret (mapped_preserved _ _ _ _ Loop M)
ltac:(unfold heap_ptr_at;rewrite G;exact Hp) Range Al Cp Count
ltac:(unfold has_word;rewrite(framed_sound (strlit "slice_arr") db_capacity eq_refl b mid None Loop Logic.I);exact(Slot (strlit "slice_arr") _ ltac:(discriminate) Base))
ltac:(rewrite Size;exact Bounds) ltac:(rewrite G;exact St) ltac:(rewrite G;exact Pad) ltac:(rewrite G;exact Out) As Ap S P O Lo Tail)
as(V & Kept & keys & nodes & order & Idx).
split;[exact V|];split;[change(memory z a=memory s a);rewrite Kept,Mem;reflexivity|].
exists cap,keys,nodes,order;split;[exact Bounds|];rewrite Size in Idx.
apply(database_index_below_write z _ tab keys nodes order cap n Idx);reflexivity.
Qed.
End Qz87f.
