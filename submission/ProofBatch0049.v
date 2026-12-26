From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0046 ProofBatch0043 ProofBatch0037 ProofBatch0013 ProofBatch0004 ProofBatch0005 ProofBatch0009 ProofBatch0042 ProofBatch0038 ProofBatch0012 ProofBatch0022 ProofBatch0030 ProofBatch0018 ProofBatch0026 ProofBatch0044 ProofBatch0036 ProofBatch0024 ProofBatch0048 ProofBatch0015 ProofBatch0025 ProofBatch0006 ProofBatch0023 ProofBatch0010 ProofBatch0011 ProofBatch0007 ProofBatch0027 ProofBatch0016 ProofBatch0020 ProofBatch0029 ProofBatch0021 ProofBatch0033 ProofBatch0028 ProofBatch0035 ProofBatch0034 ProofBatch0039 ProofBatch0001 ProofBatch0008 ProofBatch0003 ProofBatch0031 ProofBatch0032 ProofBatch0041 ProofBatch0045 ProofBatch0047 ProofBatch0019 ProofBatch0040.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.list.src Require list.

Module Qzb00.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz7e9 Qz7e7 Qz5bd.
Import Qz1b6 Qz19f Qz987 Qz988 Qz9c Qz5c2 Qz5c6 Qz5c0 Qz1c0 Qz55b.
Import lemmas.
Import Qz822 Qz2c1 Qz3cf Qzb0 Qz1a1 Qz5c0.
Import panLang.
Import Qz9a9 Qz81b Qz80b Qz257 Qz989.
Import Parameters.
Import alignment.
Import Qz353 Qz351 Qz9cc Qz9cd Qz350 Qz89e.
Import Qz78f Qza2 Qz505 Qz9d8 Qz864 Qz255 Qz785 Qz489 Qz30f Qz1dd Qza1 Qz256 Qz257 Qz795.
Import Qzafe Qz1d1 Qz8a5 Qzaff Qz9aa Qz9cb Qz1e3 Qz1d0.
Import extra.
Definition account_read_names:=Eval vm_compute in grow_preparation 18 [strlit "get_account"].
Definition account_read_member f:=existsb(fun g=>bool_decide(f=g))account_read_names.
Example account_ts_frame:
forallb(Qz257.entry_ok(strlit "ts")account_read_member)(functions guestAst)=true /\
keeps_key(strlit "ts")account_read_member(function_body guestFn_get_account)=true /\
keeps_key(strlit "ts")account_read_member(function_body guestFn_get_account_optional)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma code_row_from_account_return {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls val z, extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args /\
lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
forall owner tab stop,w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->code_row_at z owner tab stop ->code_row_at t owner tab stop.
Proof.
intros M H Hi Run;destruct(sender_account_from_optional s t hp ret M H Hi Run)as(args & ls & val & z & A & L & Get & Frame).
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]].
intros owner tab stop O T (Ts & Slot & Fit & Table).
destruct account_ts_frame as(Closed & Full & Opt).
assert(Dom:memaddrs t=memaddrs z)by(rewrite(proj1(evaluate_invariants _ _ _ _ Run)),(proj1(evaluate_invariants _ _ _ _ Get));reflexivity).
split.
- rewrite(run_keeps_key _ _ Closed (function_body guestFn_get_account,s) (proj1 M) Full _ _ Run).
rewrite(run_keeps_key _ _ Closed (function_body guestFn_get_account_optional,set_locals ls(dec_clock s)) (proj1 M) Opt _ _ Get)in Ts;exact Ts.
- split;[split;[rewrite Dom;exact(proj1 Slot)|unfold gas_cell;rewrite Frame;[exact(proj2 Slot)|change(w2n(owner+n2w 40)%w<w2n hp);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|split;[exact Fit|]].
apply(empty_header_transport z t stop stop tab _ _ _ Table (N.le_refl _) Dom).
intros off Small;unfold gas_cell;rewrite Frame;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qzb00.

Module Qzb01.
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
Import Qz4b1 Qz1d9 Qz128.
Import Qz9d Qz1a0 Qz354 Qz355 Qz99 Qz9c Qzd9 Qz9b.
Local Opaque evaluate guest_table.
Import Qzafd Qz9d8 Qz9d9 Qz818 Qz81e Qz5be Qz7f3 Qz51e Qz1bd Qz81f Qz5dc Qz848 Qz5c0 Qz1c0 Qz257 Qz96 Qz5bd Qz83c Qzb.
Theorem new_environment_heap_prefix {F}(s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_te_new,s)=(Some(panSem.Return ret),t) ->
exists m,heap_ptr_at s m /\ret=ValWord m /\
(w2n m+200<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 200) val C eq_refl B) as(m & Hp & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "te")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "te")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(cleared_range st z m 200 _ eq_refl eq_refl ltac:(reflexivity) Room Clear) as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.

Import Qzb00.
Local Definition ctor (env:bool):=(if env then function_body guestFn_te_new else function_body guestFn_msg_new).


Lemma code_row_older_memory {F}(s t:state 64 F) (hp owner tab stop:word 64):
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
w2n owner+48<=w2n hp ->w2n tab+88<=w2n hp ->w2n stop<=w2n hp ->
(code_row_at s owner tab stop \/observed_code_row s owner tab stop) ->
code_row_at t owner tab stop \/observed_code_row t owner tab stop.
Proof.
intros G Dom Byte Same O T S Row.
assert(Slot:gas_cell t owner 40=gas_cell s owner 40)by(unfold gas_cell;apply Same;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia).
destruct Row as[Empty|(Ts & (D & Field) & ks & ns & ord & half & pos & next & Ready & Bound & Count & Min & Ak & An & Ao & End)].
- left;apply(code_row_frame_cells s t owner tab stop Empty G Dom Slot);intros off Small.
unfold gas_cell;apply Same;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- right;split;[rewrite G;exact Ts|split;[split;[rewrite Dom;exact D|exact(eq_trans Slot Field)]|]].
exists ks,ns,ord,half,pos,next;split;[|auto 8].
apply(frame_routed_table s t tab ks ns ord 52 56 7 (2*half) pos next Ready (proj2 Bound) Ak eq_refl ltac:(unfold table_key_width;lia) Dom Byte).
intros seg len a Member (Low & High);pose proof Ready as((Lay & _) & _).
pose proof(table_segments_fit s tab ks ns ord pos 52 56 (2*half) stop Lay End seg len Member);apply Same;lia.
Qed.
End Qzb01.

Module Qzb02.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz92 Qz94.
Open Scope N_scope.
Import Qzba Qzb9 Qz14a Qzc Qz175.
Local Opaque evaluate.
Import Qz176.
Lemma nonzero_prefix_loop {F} bs (s:state 64 F) p i n :
has_word s (strlit "p") p -> has_word s idx_key i -> has_word s (strlit "n") n ->
w2n i+N.of_nat(List.length bs)<=w2n n -> length_bytes s p i bs ->zero_flag bs=n2w 0 ->
checks s (While (fst zero_parts) (snd zero_parts))
(fun _=>False) (fun v=>v=ValWord(n2w 0)).
Proof.
revert s i;induction bs as [|b rest IH];intros s i P I L Bound Bytes Nonzero r t E;
change (fst zero_parts) with (Cmp Lower (Var Local idx_key) (Var Local (strlit "n")):exp 64) in E;
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
assert (G:eval s (Cmp Lower (Var Local idx_key) (Var Local (strlit "n")))=Some(ValWord(if w2n i <? w2n n then n2w 1 else n2w 0))) by
(cbn [eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n;reflexivity);rewrite G in E.
- discriminate Nonzero.
- change (w2n i+N.of_nat(Datatypes.S(List.length rest))<=w2n n) in Bound;rewrite Nat2N.inj_succ in Bound.
assert (D:(w2n i <? w2n n)=true) by (apply N.ltb_lt;lia).
rewrite D in E;cbn [ValWord] in E;destruct (clock s=?0);[injection E as <- <-;exact Logic.I|];rewrite fix_clock_evaluate in E.
destruct Bytes as [Byte Rest];rewrite (zero_step_result (dec_clock s) p i b P I Byte) in E.
destruct (decide (b=n2w 0)) as [Z|NZ].
+ set (u:=set_var idx_key (ValWord(next_acc i)) (dec_clock s)) in *.
eapply (IH u (next_acc i));[| | | | | |exact E].
* unfold u,has_word,idx_key;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact P.
* unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* unfold u,has_word,idx_key;cbn [set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;exact L.
* unfold next_acc,word_add;rewrite w2n_n2w;change (w2n (n2w 1:word 64)) with 1;rewrite N.mod_small by (pose proof(w2n_lt n);lia);lia.
* eapply (length_bytes_data s);[reflexivity|reflexivity|reflexivity|exact Rest].
* subst b;exact Nonzero.
+ injection E as <- <-;reflexivity.
Qed.
Theorem is_zero_bytes_nonzero_prefix {F} (s t:state 64 F) p n bs v :
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
N.of_nat(List.length bs)<=w2n n -> length_bytes s p (n2w 0) bs ->zero_flag bs=n2w 0 ->
evaluate(zero_bytes,s)=(Some(panSem.Return v),t) -> v=ValWord(n2w 0).
Proof.
intros P L Width Bytes Nonzero E.
assert (H:checks s zero_bytes (fun _=>False) (fun x=>x=ValWord(n2w 0))).
{ apply checks_dec;intros i [= <-];apply checks_seq.
set (st:=set_var idx_key (ValWord(n2w 0)) s).
assert (V:has_word st (strlit "p") p /\ has_word st idx_key (n2w 0) /\ has_word st (strlit "n") n).
{ unfold st,has_word,idx_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as (P' & I & L');intros r u R;pose proof (nonzero_prefix_loop bs st p (n2w 0) n P' I L' Width (length_bytes_data s st _ _ _ eq_refl eq_refl eq_refl Bytes) Nonzero r u R) as Post.
destruct r as [res|];[destruct res;exact Post|];contradiction. }
exact (H _ _ E).
Qed.
End Qzb02.

Module Qzb03.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qza1 Qz2d2 Qz1e Qz2c6.
Import Qz2d0 Qz2d4 Qz373.
Import Qz375 Qz202 Qza0 Qz378 Qz36a Qz36b Qz352.
Lemma no_code_dispatch_memory {F} (s t:state 64 F) msg r:
has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word(n2w 0) ->
evaluate(prologue_dispatch,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros Msg Zero Run.
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg) as Addr.
rewrite evaluate_eqn in Run;cbn [prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body] in Run.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w)) as [Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out) as Bad;unfold Qzb.increment in Bad;rewrite Bad in Run;injection Run as _ <-;reflexivity. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Zero) as Read;unfold Qzb.increment in Read;rewrite Read in Run.
assert(Sh:bool_decide(One=shape_of(ValWord(n2w 0:word 64)))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in Run;cbn iota in Run.
lazymatch type of Run with context[evaluate(Seq ?x ?y,?st)]=>set(entry:=st) in Run;rewrite(evaluate_eqn(Seq x y)) in Run end.
cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body eval] in Run.
change(FLOOKUP(locals entry)(strlit "ca")) with (Some(ValWord(n2w 0:word 64))) in Run.
cbn in Run.
repeat first [rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run
|rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run
|rewrite(evaluate_eqn(panLang.Return _)) in Run;cbn [evaluate_body eval] in Run].
destruct(_<=?_) in Run;injection Run as _ <-;reflexivity.
Qed.
End Qzb03.

Module Qzb04.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qza1 Qz2d2 Qz1e Qz2c6.
Import Qz2d0 Qz2d4 Qz373.
Import Qz375 Qz202 Qza0 Qz378 Qz36a Qz36b Qz352.
Import Qz4b9 Qz4bc Qz285 Qz2e8.
Import Qz4bb.
Definition lookup_branch:prog 64:=match prologue_dispatch with Dec _ _ _ (Seq (If _ b _) _)=>b|_=>panLang.Skip end.
Definition index_misses {F} (s:state 64 F) addr:=forall (entry last:state 64 F) rv,
memory_globals entry=memory_globals s ->has_word entry(strlit "addr")addr ->
evaluate(function_body guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma missed_lookup_memory {F} (s t:state 64 F) addr r:
mapped s ->has_word s(strlit "ca")addr ->index_misses s addr ->
evaluate(lookup_branch,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros M Ca Miss E;rewrite evaluate_eqn in E;cbn [lookup_branch prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval] in E.
rewrite Ca in E;cbn [option.OPTION_BIND] in E.
unfold lookup_code in E;rewrite(proj1 M),index_declaration in E.
destruct(_ && _)%bool in E;[|injection E as _ <-;reflexivity].
destruct(clock s=?0) in E;[injection E as _ <-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_precompile_index,?st)]=>set(entry:=st) in E end.
destruct(evaluate(function_body guestFn_precompile_index,entry)) as [out last] eqn:Run in E.
pose proof(index_read_only entry last out (proj1 M) Run) as Safe.
destruct out as [res|];[destruct res|];try solve[injection E as _ <-;exact Safe].
rewrite(Miss entry last v eq_refl eq_refl Run) in E.
destruct(_ && _)%bool in E;[|injection E as _ <-;exact Safe].
rewrite(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
lazymatch type of E with context[FLOOKUP (locals ?st)(strlit "pi")]=>change(FLOOKUP(locals st)(strlit "pi")) with (Some(ValWord(n2w 0:word 64))) in E end.
cbn in E;rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E;injection E as _ <-;exact Safe.
Qed.
Import Qzb03 Qza2.
Definition lookup_suffix:prog 64:=match prologue_dispatch with Dec _ _ _ (Seq _ b)=>b|_=>panLang.Skip end.
Lemma lookup_suffix_memory {F}:@preserves_data F lookup_suffix.
Proof. apply(read_only_sound no_reads no_reads_sound);reflexivity. Qed.
Lemma missed_dispatch_memory {F} (s t:state 64 F) msg addr r:
mapped s ->has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word addr ->
index_misses s addr ->evaluate(prologue_dispatch,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros M Msg Ca Miss E;destruct(classical_dec(addr=n2w 0)) as [->|Nz].
{ exact(no_code_dispatch_memory s t msg r Msg Ca E). }
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg) as Addr.
rewrite evaluate_eqn in E;cbn [prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body] in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w)) as [Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out) as Bad;unfold Qzb.increment in Bad;rewrite Bad in E;injection E as _ <-;reflexivity. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Ca) as Read;unfold Qzb.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st) in E;change b with lookup_suffix in E;rewrite(evaluate_eqn(Seq a lookup_suffix)) in E end.
cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
change(FLOOKUP(locals entry)(strlit "ca")) with (Some(ValWord addr)) in E.
assert(Guard:bool_decide(addr=n2w 0)=false) by (destruct(bool_decide(addr=n2w 0)) eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn [word_cmp ValWord] in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with lookup_branch in E end.
destruct(evaluate(lookup_branch,entry)) as [o u] eqn:P in E.
pose proof(missed_lookup_memory entry u addr o M eq_refl Miss P) as Keep.
destruct o;[injection E as _ <-;exact Keep|].
destruct(evaluate(lookup_suffix,u)) as [q v] eqn:Q in E;injection E as _ <-;rewrite ?Q.
exact(eq_trans(lookup_suffix_memory u v q (eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M)) Q) Keep).
Qed.
End Qzb04.

Module Qzb05.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qzd Qzf Qzb Qz99 Qzc4 Qzb0 Qz135 Qzc7 Qz1d6 Qz128 Qzd9 Qz166 Qz171 Qz12c Qzfa.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz1d7.
Import Qz98 Qz8e Qz18e.
Import Qz1d8 Qz9d Qz9c Qz129 Qz13a Qza8 Qz1d9 Qz136 Qzb4.
Import Qz1da Qz133 Qz162.
Import MessageFields Qz9a Qz96 Qz8a.
Import alignment.
Import Qz25b Qz1c6.
Import Qza1 Qz2d2 Qz1e Qz2c6.
Import Qz2d0 Qz2d4 Qz373.
Import Qz375 Qz202 Qza0 Qz378 Qz36a Qz36b Qz352.
Import Qz4b9 Qz4bc Qz285 Qz2e8.
Import Qz4bb.
Import Qzb04 Qz3b0 Qz2bf Qz554.
Definition disable_test:=Cmp Equal (header_load(strlit "msg")168)(Const(n2w 0)).
Definition disabled_arm:=match lookup_branch with DecCall _ _ _ _ (If _ (Seq a _) _)=>a|_=>Skip end.
Lemma disabled_arm_memory {F}(s t:state 64 F)msg r:
has_word s(strlit "msg")msg ->gas_cell s msg 168=panSem.Word(n2w 1) ->
evaluate(disabled_arm,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros Msg Flag E.
change(evaluate(If disable_test (Call(Some(None,None))(strlit "run_precompile")[Var Local(strlit "pi")]) Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s disable_test)as[[[w]| |]|]eqn:T;try solve[injection E as _ <-;reflexivity].
assert(w=n2w 0).
{ unfold disable_test in T;cbn[eval]in T.
destruct(eval s(header_load(strlit "msg")168))as[[[v]| |]|]eqn:R;try discriminate T.
destruct(local_field_pointer s _ _ v R)as(p & P & Read);unfold has_word in P,Msg;rewrite Msg in P;injection P as <-.
rewrite Flag in Read;injection Read as <-;now injection T. }
subst w;cbn in E;rewrite(evaluate_eqn Skip)in E;injection E as _ <-;reflexivity.
Qed.

Definition selected_index:=match lookup_branch with DecCall _ _ _ _ b=>b|_=>Skip end.
Lemma disabled_selected_memory {F}(s t:state 64 F)msg r:
has_word s(strlit "msg")msg ->gas_cell s msg 168=panSem.Word(n2w 1) ->
evaluate(selected_index,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros Msg Flag E;change(evaluate(If (Cmp NotEqual (Var Local(strlit "pi"))(Const(n2w 0))) (Seq disabled_arm (Return(Const(n2w 1)))) Skip,s)=(r,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[w]| |]|]eqn:G in E;try solve[injection E as _ <-;reflexivity].
destruct(negb _)in E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(disabled_arm,s))as[[exit|] u]eqn:A in E;pose proof(disabled_arm_memory s u msg _ Msg Flag A)as Kept.
+ injection E as _ <-;exact Kept.
+ rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;injection E as _ <-;exact Kept.
- rewrite evaluate_eqn in E;injection E as _ <-;reflexivity.
Qed.

Import Qzb03 Qza2.
Definition installed_index_miss {F}(s:state 64 F) addr:=forall(entry last:state 64 F) rv,
state_frame entry=state_frame s ->has_word entry(strlit "addr")addr ->
evaluate(function_body guestFn_precompile_index,entry)=(Some(panSem.Return rv),last) ->rv=ValWord(n2w 0).
Lemma guarded_lookup_memory {F} (s t:state 64 F) addr msg r:
mapped s ->has_word s(strlit "ca")addr ->has_word s(strlit "msg")msg ->(installed_index_miss s addr \/gas_cell s msg 168=panSem.Word(n2w 1)) ->
evaluate(lookup_branch,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros M Ca Msg Flag E;rewrite evaluate_eqn in E;cbn [lookup_branch prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body extra.OPT_MMAP eval] in E.
rewrite Ca in E;cbn [option.OPTION_BIND] in E.
unfold lookup_code in E;rewrite(proj1 M),index_declaration in E.
destruct(_ && _)%bool in E;[|injection E as _ <-;reflexivity].
destruct(clock s=?0) in E;[injection E as _ <-;reflexivity|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(function_body guestFn_precompile_index,?st)]=>set(entry:=st) in E end.
destruct(evaluate(function_body guestFn_precompile_index,entry)) as [out last] eqn:Run in E.
pose proof(index_read_only entry last out (proj1 M) Run) as Safe.
destruct out as [res|];[destruct res|];try solve[injection E as _ <-;exact Safe].
destruct(_ && _)%bool in E;[|injection E as _ <-;exact Safe].
lazymatch type of E with context[evaluate(?b,?st)]=>change b with selected_index in E;set(next:=st)in E end.
destruct(evaluate(selected_index,next))as[q u]eqn:End in E;injection E as _ <-.
destruct Flag as[Miss|Flag].
{ pose proof(Miss entry last v eq_refl eq_refl Run)as Value.
unfold next in End;rewrite Value in End;rewrite evaluate_eqn in End;cbn[selected_index lookup_branch prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body eval set_var set_locals locals]in End.
rewrite FLOOKUP_UPDATE in End;cbn in End;rewrite(evaluate_eqn Skip)in End;injection End as _ <-;exact Safe. }
refine(eq_trans (disabled_selected_memory next u msg q _ _ End) Safe).
- unfold next,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
- unfold gas_cell;change(memory last(msg+n2w 168)%w=panSem.Word(n2w 1));rewrite(f_equal fst Safe:memory last=memory s);exact Flag.
Qed.
Lemma guarded_dispatch_memory {F} (s t:state 64 F) msg addr r:
mapped s ->has_word s(strlit "msg")msg ->gas_cell s msg 104=panSem.Word addr ->
(installed_index_miss s addr \/gas_cell s msg 168=panSem.Word(n2w 1)) ->evaluate(prologue_dispatch,s)=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros M Msg Ca Flag E;destruct(classical_dec(addr=n2w 0)) as [->|Nz].
{ exact(no_code_dispatch_memory s t msg r Msg Ca E). }
pose proof(increment_eval s (strlit "msg") msg (n2w 104) Msg) as Addr.
rewrite evaluate_eqn in E;cbn [prologue_dispatch prologue function_body guestFn_frame_prologue body evaluate_body] in E.
destruct(classical_dec(memaddrs s(msg+n2w 104)%w)) as [Dom|Out].
2:{ pose proof(inaccessible_slot s _ _ Addr Out) as Bad;unfold Qzb.increment in Bad;rewrite Bad in E;injection E as _ <-;reflexivity. }
pose proof(read_stored_scalar s _ _ _ Addr Dom Ca) as Read;unfold Qzb.increment in Read;rewrite Read in E.
assert(Sh:bool_decide(One=shape_of(ValWord addr))=true) by(apply bool_decide_spec;reflexivity);rewrite Sh in E.
lazymatch type of E with context[evaluate(Seq ?a ?b,?st)]=>set(entry:=st) in E;change b with lookup_suffix in E;rewrite(evaluate_eqn(Seq a lookup_suffix)) in E end.
cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in E;cbn [evaluate_body eval] in E.
change(FLOOKUP(locals entry)(strlit "ca")) with (Some(ValWord addr)) in E.
assert(Guard:bool_decide(addr=n2w 0)=false) by (destruct(bool_decide(addr=n2w 0)) eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
cbn [word_cmp ValWord] in E;rewrite Guard in E.
change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E.
lazymatch type of E with context[evaluate(?p,entry)]=>change p with lookup_branch in E end.
destruct(evaluate(lookup_branch,entry)) as [o u] eqn:P in E.
assert(Bind:has_word entry(strlit "msg")msg)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
pose proof(guarded_lookup_memory entry u addr msg o M eq_refl Bind Flag P)as Keep.
destruct o;[injection E as _ <-;exact Keep|].
destruct(evaluate(lookup_suffix,u)) as [q v] eqn:Q in E;injection E as _ <-;rewrite ?Q.
exact(eq_trans(lookup_suffix_memory u v q (eq_trans(evaluate_code_invariant _ _ _ _ P)(proj1 M)) Q) Keep).
Qed.
End Qzb05.

Module Qzb06.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzd Qzf Qzb Qz92 Qz94.
Open Scope N_scope.
Import Qzba Qzb9 Qz14a Qzc Qz175.
Import Qz174 Qz176 Qz8b Qz135 Qza1 Qza2.
Local Opaque evaluate guest_table.
Import Qzb02 Qzb05 Qz177 Qza0 Qz176 Qzba Qz1e.
Theorem nonzero_index_prefix {F}(s:state 64 F) addr bs:
code s=guest_table ->N.of_nat(List.length bs)<=18 ->length_bytes s addr(n2w 0)bs ->
zero_flag bs=n2w 0 ->installed_index_miss s addr.
Proof.
intros C W Bytes Zero entry last rv Eq A Run.
assert(Ce:code entry=guest_table)by(change(code(state_frame entry)=guest_table);rewrite Eq;exact C).
destruct (scoped_call _ _ _ _ _ _ _ _ (or_intror(ex_intro _ rv eq_refl)) Run)
as(args & pc & ls & sh & ret & u & fin & Args & Lookup & Call & Tail & End).
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite Ce,zero_lookup_args in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(b:=st)in Call end.
assert(B:length_bytes b addr(n2w 0)bs).
{ apply(length_bytes_data s b);[exact(f_equal (@memory _ _) Eq)|exact(f_equal (@memaddrs _ _) Eq)|exact(f_equal (@be _ _) Eq)|exact Bytes]. }
assert(P:has_word b(strlit "p")addr /\has_word b(strlit "n")(n2w 18)).
{ split;unfold b,has_word;change(locals(set_locals _ _))with(FEMPTY |+ (strlit "p",ValWord addr) |+ (strlit "n",ValWord(n2w 18)));rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(is_zero_bytes_nonzero_prefix b u addr(n2w 18) bs ret (proj1 P)(proj2 P) W B Zero Call)as V;subst ret.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail;cbn in Tail.
rewrite evaluate_eqn in Tail;injection Tail as <- _;reflexivity.
Qed.
End Qzb06.

Module Qzb07.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz9d1 Qz176 Qzba Qzb06 Qzb05 Qzf.
Open Scope N_scope.

Definition high_address_bytes (hi:word 64):list(word 64):=
List.map(fun shift=>n2w ((N.shiftr(w2n hi)shift) mod 256))[24;16;8;0].
End Qzb07.

Module Qzb08.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1e4 Qz854 Qz3b0 Qz545 Qza0.
Definition byte_result {F}(s t:state 64 F) (dst value:word 64):=forall a,
loaded_byte t a=if decide(a=dst)then Some(w2w value)else loaded_byte s a.
Lemma encode_byte_step {F}(s t:state 64 F) p v off rhs value tail ret:
has_word s(strlit "p")p ->has_word s(strlit "v")v ->eval s rhs=Some(ValWord value) ->
evaluate(Seq(StoreByte (local_offset_expr(strlit "p") off)rhs)tail,s)=(Some(panSem.Return ret),t) ->
exists u,has_word u(strlit "p")p /\has_word u(strlit "v")v /\byte_result s u (p+n2w off)%w value /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros P V Val E;destruct(seq_return_after _ _ _ _ _ (fun a b v R=>byte_assign_exit (StoreByte (local_offset_expr(strlit "p")off)rhs) eq_refl a b _ R) E)as(u & W & End).
pose proof(store_byte_locals _ _ _ _ W)as L.
destruct(scalar_byte_store s u _ _ _ value (local_offset_value s _ off p P) Val W)as[At Other].
exists u;split;[unfold has_word;rewrite L;exact P|split;[unfold has_word;rewrite L;exact V|split;[|exact End]]].
intros a;destruct(decide _)as[->|D];auto.
Qed.
Theorem encoded_word32 {F}(s t:state 64 F) p v ret:
has_word s(strlit "p")p ->has_word s(strlit "v")v ->
evaluate(function_body guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->
forall a,loaded_byte t a=
if decide(a=(p+n2w 3)%w)then Some(w2w v)else
if decide(a=(p+n2w 2)%w)then Some(w2w (word_lsr v 8))else
if decide(a=(p+n2w 1)%w)then Some(w2w (word_lsr v 16))else
if decide(a=(p+n2w 0)%w)then Some(w2w (word_lsr v 24))else
loaded_byte s a.
Proof.
intros P0 V0 Run;set(s0:=s)in *.
destruct(encode_byte_step s0 t p v 0 (panLang.Shift ast.Lsr (Var Local(strlit "v")) (Const(n2w 24))) (word_lsr v 24) _ ret P0 V0 ltac:(cbn[eval];rewrite V0;reflexivity) Run)as(s1 & P1 & V1 & B1 & Tail1).
destruct(encode_byte_step s1 t p v 1 (panLang.Shift ast.Lsr (Var Local(strlit "v")) (Const(n2w 16))) (word_lsr v 16) _ ret P1 V1 ltac:(cbn[eval];rewrite V1;reflexivity) Tail1)as(s2 & P2 & V2 & B2 & Tail2).
destruct(encode_byte_step s2 t p v 2 (panLang.Shift ast.Lsr (Var Local(strlit "v")) (Const(n2w 8))) (word_lsr v 8) _ ret P2 V2 ltac:(cbn[eval];rewrite V2;reflexivity) Tail2)as(s3 & P3 & V3 & B3 & Tail3).
destruct(encode_byte_step s3 t p v 3 (Var Local(strlit "v")) v _ ret P3 V3 V3 Tail3)as(s4 & P4 & V4 & B4 & Tail4).
rewrite evaluate_eqn in Tail4;cbn[evaluate_body eval]in Tail4;injection Tail4 as _ <-;intro a.
change(loaded_byte (empty_locals s4) a)with(loaded_byte s4 a).
rewrite B4,B3,B2,B1;reflexivity.
Qed.

Import Qzb07 Qzba Qzb9.
Lemma shifted_prefix_byte (v:word 64) n:
n2w ((N.shiftr(w2n v)n)mod 256)=w2w(w2w(word_lsr v n):word 8):>word 64.
Proof. unfold w2w;rewrite w2n_n2w,w2n_lsr,N.shiftr_div_pow2;reflexivity. Qed.
Theorem word32_prefix {F}(s t:state 64 F) p v ret:
w2n p+4<=dimword 64 ->has_word s(strlit "p")p ->has_word s(strlit "v")v ->
evaluate(function_body guestFn_st_be32,s)=(Some(panSem.Return ret),t) ->
length_bytes t p(n2w 0)(high_address_bytes v).
Proof.
intros Fit P V Run;pose proof(encoded_word32 s t p v ret P V Run)as Bytes.
cbn[high_address_bytes List.map length_bytes next_acc].
repeat rewrite word_add_n2w.
assert(D:forall i j,i<4 ->j<4 ->i<>j ->(p+n2w i)%w<>(p+n2w j)%w).
{ intros i j I J N Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
repeat split.
- exists(w2w (word_lsr v 24):word 8);split.
+ change(loaded_byte t (p+n2w 0)%w=Some(w2w (word_lsr v 24)));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ apply shifted_prefix_byte.
- exists(w2w (word_lsr v 16):word 8);split.
+ change(loaded_byte t (p+n2w 1)%w=Some(w2w (word_lsr v 16)));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ apply shifted_prefix_byte.
- exists(w2w (word_lsr v 8):word 8);split.
+ change(loaded_byte t (p+n2w 2)%w=Some(w2w (word_lsr v 8)));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ apply shifted_prefix_byte.
- exists(w2w v:word 8);split.
+ change(loaded_byte t (p+n2w 3)%w=Some(w2w v));rewrite Bytes.
repeat match goal with |-context[decide ?prop]=>let H:=fresh "Case" in destruct(decide prop)as[H|H];try contradiction;try solve[exfalso;eapply D;[| | |exact H];lia]end;reflexivity.
+ unfold w2w;rewrite w2n_n2w;reflexivity.
Qed.
End Qzb08.

Module Qzb09.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzb08 Qz1e4 Qz545.
Lemma word_store_call {F} f body(s t:state 64 F) dst rhs tail ret p v:
FLOOKUP guest_table f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->
code s=guest_table ->eval s dst=Some(ValWord p) ->eval s rhs=Some(ValWord v) ->
evaluate(Seq(Call(Some(None,None))f[dst;rhs])tail,s)=(Some(panSem.Return ret),t) ->
exists en z rv,code en=guest_table /\has_word en(strlit "p")p /\ has_word en(strlit "v")v /\
(forall a,loaded_byte en a=loaded_byte s a) /\evaluate(body,en)=(Some(panSem.Return rv),z) /\
evaluate(tail,set_locals(locals s)z)=(Some(panSem.Return ret),t).
Proof.
intros Fn C D V E;destruct(call_then_return _ _ _ _ _ _ E)as(vs & pc & ls & sh & rv & z & Args & L & Call & End).
cbn[extra.OPT_MMAP]in Args;rewrite D,V in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>exists st,z,rv end;repeat split;auto.
Qed.
Lemma store32_earlier_bytes {F}(s t:state 64 F)p v rv:
has_word s(strlit "p")p ->has_word s(strlit "v")v ->w2n p+4<=dimword 64 ->
evaluate(function_body guestFn_st_be32,s)=(Some(panSem.Return rv),t) ->
forall a,w2n a<w2n p ->loaded_byte t a=loaded_byte s a.
Proof.
intros P V Fit Run a Earlier;rewrite(encoded_word32 s t p v rv P V Run a).
repeat match goal with |- context[decide ?prop]=>let H:=fresh "Same" in destruct(decide prop)as[H|H];[subst a;rewrite frame_slot_offset in Earlier by lia;lia|]end;reflexivity.
Qed.
Definition aligned_store_guard:exp 64:=Cmp Equal(Op And[Var Local(strlit "p");Const(n2w 7)])(Const(n2w 0)).
Lemma unaligned_store_guard {F}(s:state 64 F)p:has_word s(strlit "p")p ->w2n p mod 8=4 ->
eval s aligned_store_guard=Some(ValWord(n2w 0)).
Proof.
intros P Off;cbn[aligned_store_guard eval extra.OPT_MMAP];rewrite P.
change(word_and(n2w 7:word 64)word_T)with(n2w 7:word 64).
change(Some(ValWord(if bool_decide(word_and p (n2w 7)=n2w 0) then (n2w 1:word 64) else n2w 0))=Some(ValWord(n2w 0))).
unfold word_and;change(w2n(n2w 7:word 64))with(N.ones 3);rewrite N.land_ones.
change(w2n p mod 2^3)with(w2n p mod 8);rewrite Off;reflexivity.
Qed.
Theorem store64_earlier_unaligned {F}(s t:state 64 F)p v ret:
code s=guest_table ->has_word s(strlit "p")p ->has_word s(strlit "v")v ->
w2n p mod 8=4 ->w2n p+8<=dimword 64 ->
evaluate(function_body guestFn_st_be64,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<w2n p ->loaded_byte t a=loaded_byte s a.
Proof.
intros C P V Off Fit Run a Early;cbv [function_body guestFn_st_be64 body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g]=>change g with aligned_store_guard in Run end.
rewrite(unaligned_store_guard s p P Off)in Run;cbn iota in Run;rewrite(evaluate_eqn Skip)in Run;cbn[evaluate_body]in Run.
destruct(word_store_call _ _ s t (Var Local(strlit "p")) (panLang.Shift ast.Lsr (Var Local(strlit "v"))(Const(n2w 32))) _ ret p (word_lsr v 32) store32_lookup C P ltac:(cbn[eval];rewrite V;reflexivity) ltac:(exact Run))
as(en & z & rv & Ce & Pe & Ve & Data & B & Tail).
set(u:=set_locals(locals s)z)in Tail.
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)Ce).
destruct(word_store_call _ _ u t _ (Var Local(strlit "v")) _ ret (p+n2w 4)%w v store32_lookup Cu (local_offset_value u _ 4 p P) V Tail)
as(en2 & last & rv2 & _ & P2 & V2 & Data2 & B2 & End).
rewrite evaluate_eqn in End;injection End as _ <-.
change(loaded_byte last a=loaded_byte s a).
assert(A:w2n(p+n2w 4)%w=w2n p+4)by(rewrite frame_slot_offset by lia;reflexivity).
rewrite(store32_earlier_bytes _ _ _ _ _ P2 V2 ltac:(lia) B2 a ltac:(lia)),Data2.
change(loaded_byte z a=loaded_byte s a);rewrite(store32_earlier_bytes _ _ p (word_lsr v 32) rv Pe Ve ltac:(lia) B a Early);apply Data.
Qed.
End Qzb09.

Module Qzb0a.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzb09 Qzb08 Qz1e4 Qz545 Qzb07 Qzba Qzb9.
Lemma high_prefix_frame {F}(s t:state 64 F)p hi:
(forall i,i<4 ->loaded_byte t(p+n2w i)%w=loaded_byte s(p+n2w i)%w) ->
length_bytes s p(n2w 0)(high_address_bytes hi) ->length_bytes t p(n2w 0)(high_address_bytes hi).
Proof.
intros Keep.
assert(One:forall i b,i<4 ->prefix_byte s (p+n2w i)%w b ->prefix_byte t (p+n2w i)%w b).
{ intros i b Small (w & R & ->);exists w;split;[change(loaded_byte t(p+n2w i)%w=Some w);rewrite Keep by exact Small;exact R|reflexivity]. }
cbn[high_address_bytes List.map length_bytes next_acc];repeat rewrite word_add_n2w.
intros(B0 & B1 & B2 & B3 & _);repeat split.
- exact(One 0 _ ltac:(lia) B0).
- exact(One 1 _ ltac:(lia) B1).
- exact(One 2 _ ltac:(lia) B2).
- exact(One 3 _ ltac:(lia) B3).
Qed.
Theorem address_write_high_bytes {F}(s t:state 64 F)p hi mid lo ret:
code s=guest_table ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->
has_word s(strlit "out")p ->has_word s(strlit "hi4")hi ->has_word s(strlit "mid8")mid ->has_word s(strlit "lo8")lo ->
evaluate(function_body guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->
length_bytes t p(n2w 0)(high_address_bytes hi).
Proof.
intros C Align Fit P H M L Run.
assert(Fn:FLOOKUP guest_table(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(word_store_call _ _ s t (Var Local(strlit "out"))(Var Local(strlit "hi4")) _ ret p hi store32_lookup C P H Run)as(e1 & z1 & r1 & C1 & P1 & V1 & _ & R1 & T1).
set(u1:=set_locals(locals s)z1)in T1.
assert(Cu1:code u1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R1)C1).
destruct(word_store_call _ _ u1 t _ (Var Local(strlit "mid8")) _ ret (p+n2w 4)%w mid Fn Cu1 (local_offset_value u1 _ 4 p P) M T1)
as(e2 & z2 & r2 & C2 & P2 & V2 & D2 & R2 & T2).
set(u2:=set_locals(locals u1)z2)in T2.
assert(Cu2:code u2=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ R2)C2).
destruct(word_store_call _ _ u2 t _ (Var Local(strlit "lo8")) _ ret (p+n2w 12)%w lo Fn Cu2 (local_offset_value u2 _ 12 p P) L T2)
as(e3 & z3 & r3 & C3 & P3 & V3 & D3 & R3 & T3).
rewrite evaluate_eqn in T3;injection T3 as _ <-.
apply(high_prefix_frame z1);[|exact(word32_prefix e1 z1 p hi r1 ltac:(clear -Fit;lia) P1 V1 R1)].
intros i Small;change(loaded_byte z3(p+n2w i)%w=loaded_byte z1(p+n2w i)%w).
assert(A:forall j,j<=12 ->w2n(p+n2w j)%w=w2n p+j)by(intros j J;apply frame_slot_offset;clear -Fit J;lia).
rewrite(store64_earlier_unaligned e3 z3 _ lo r3 C3 P3 V3 ltac:(rewrite A by (clear;lia);clear -Align Fit;lia) ltac:(rewrite A by (clear;lia);clear -Align Fit;lia) R3 (p+n2w i)%w ltac:(rewrite !A by (clear -Small;lia);clear -Small;lia)),D3.
change(loaded_byte z2(p+n2w i)%w=loaded_byte z1(p+n2w i)%w).
rewrite(store64_earlier_unaligned e2 z2 _ mid r2 C2 P2 V2 ltac:(rewrite A by (clear;lia);clear -Align Fit;lia) ltac:(rewrite A by (clear;lia);clear -Align Fit;lia) R2 (p+n2w i)%w ltac:(rewrite !A by (clear -Small;lia);clear -Small;lia)),D2;reflexivity.
Qed.
End Qzb0a.

Module Qzb0b.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzb09 Qzb08 Qz1e4 Qz545 Qzb07 Qzba Qzb9.
Import Qzb0a.
Definition fill_system_address key (hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma fill_lookup {F}(s:state 64 F) f ps body rt (vs:list(panSem.v 64)) pc ls sh:
FLOOKUP(code s)f=Some(ps,(body,rt)) ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->
pc=body /\ls=FEMPTY |++ list.ZIP(list.MAP fst ps,vs).
Proof.
intros D L;unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-;auto|discriminate].
Qed.
Theorem fill_address_call_prefix {F} (s t:state 64 F) key p hi mid lo:
code s=guest_table ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p mod 8=0 ->w2n p+20<=dimword 64 ->
evaluate(fill_system_address key hi mid lo,s)=(None,t) ->length_bytes t p(n2w 0)(high_address_bytes hi).
Proof.
intros C Ptr Align Fit Write;unfold fill_system_address in Write.
destruct(ordinary_call_exit _ _ _ _ _ Write Logic.I)as(vs & b & ls & sh & val & z & Args & L & Call & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(function_body guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(fill_lookup s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(address_write_high_bytes en z p hi mid lo val C Align Fit eq_refl eq_refl eq_refl eq_refl Call)end.
Qed.
End Qzb0b.

Module Qzb0c.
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
Import Qzd5 Qzd4 Qzd Qzb0 Qzb Qz96 Qzc7 Qz136 Qz8a Qzf Qz1e Qzd9 Qzc4 Qz9c Qz9d Qz197.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1e4 Qz171 Qzb0b.
Lemma address_body_range {F}(s t:state 64 F)p ret:
code s=guest_table ->has_word s(strlit "out")p ->w2n p+20<=dimword 64 ->
evaluate(function_body guestFn_addr_from_words,s)=(Some(panSem.Return ret),t) ->
writes_in s t (w2n p) 20.
Proof.
intros C P Fit Run.
assert(Fn:FLOOKUP guest_table(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One)))by(vm_compute;reflexivity).
destruct(call_store_range _ _ s t (Var Local(strlit "out")) _ _ ret p (w2n p) 20 store32_lookup C P
(fun u z rv _ Pu B=>st_be32_writes u z p rv (w2n p) 20 Pu ltac:(lia) ltac:(lia) ltac:(lia) B) Run)as(u & Lu & Cu & Wu & Tail).
assert(Pu:has_word u(strlit "out")p)by(unfold has_word;rewrite Lu;exact P).
assert(A4:w2n(p+n2w 4)%w=w2n p+4)by(apply frame_slot_offset;lia).
destruct(call_store_range _ _ u t _ _ _ ret (p+n2w 4)%w (w2n p) 20 Fn Cu (local_offset_value u _ 4 p Pu)
(fun b z rv Code Pb B=>st_be64_writes b z _ rv (w2n p) 20 Code Pb ltac:(lia) ltac:(lia) ltac:(lia) B) Tail)as(v & Lv & Cv & Wv & More).
assert(Pv:has_word v(strlit "out")p)by(unfold has_word;rewrite Lv,Lu;exact P).
assert(A12:w2n(p+n2w 12)%w=w2n p+12)by(apply frame_slot_offset;lia).
destruct(call_store_range _ _ v t _ _ _ ret (p+n2w 12)%w (w2n p) 20 Fn Cv (local_offset_value v _ 12 p Pv)
(fun b z rv Code Pb B=>st_be64_writes b z _ rv (w2n p) 20 Code Pb ltac:(lia) ltac:(lia) ltac:(lia) B) More)as(last & _ & _ & Wlast & End).
exact(writes_in_trans _ _ _ _ _ Wu (writes_in_trans _ _ _ _ _ Wv(writes_in_trans _ _ _ _ _ Wlast(return_writes_in _ _ _ _ _ _ End)))).
Qed.

Theorem address_call_range {F}(s t:state 64 F)key p hi mid lo:
code s=guest_table ->FLOOKUP(globals s)key=Some(ValWord p) ->w2n p+20<=dimword 64 ->
evaluate(fill_system_address key hi mid lo,s)=(None,t) ->writes_in s t (w2n p) 20.
Proof.
intros C Ptr Fit W;unfold fill_system_address in W.
destruct(ordinary_call_exit _ _ _ _ _ W Logic.I)as(vs & b & ls & sh & val & z & Args & L & Call & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args;injection Args as <-.
assert(Fn:FLOOKUP(code s)(strlit "addr_from_words")=Some([(strlit "out",One);(strlit "hi4",One);(strlit "mid8",One);(strlit "lo8",One)],(function_body guestFn_addr_from_words,One)))by(rewrite C;vm_compute;reflexivity).
destruct(fill_lookup s _ _ _ _ _ _ _ _ Fn L)as[-> ->].
lazymatch type of Call with evaluate(_,?en)=_=>exact(address_body_range en z p val C eq_refl Fit Call)end.
Qed.
End Qzb0c.

Module Qzb0d.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2c1 Qzd Qzb Qzf Qz9b Qzb0 Qz1d1 Qzfe.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz428 Qz9d1 Qzb0b.
Lemma allocation_memory {F}(s t:state 64 F)key size:
code s=guest_table ->evaluate(allocate_global_bytes key size,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;unfold allocate_global_bytes in E;rewrite evaluate_eqn in E;cbn [evaluate_body OPT_MMAP eval option.OPTION_BIND] in E.
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct(negb _) in E;[discriminate E|];destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a) in * end.
assert(Bytes:has_word entry(strlit "n")(n2w size)) by (unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return entry z _ _ C Bytes B) as (base & At & Room & Lim & -> & Mem & G).
exact Mem.
Qed.
Definition signature_word key off (v:word 64):prog 64:=
Call(Some(None,None))(strlit "st_be64")[Op asm.Add[Var Global key;Const(n2w off)];Const v].
Inductive signature_initialization (key:mlstring):prog 64->Prop:=
| signature_done:signature_initialization key (panLang.Return(Const(n2w 0)))
| signature_store off value tail:off<=24 ->signature_initialization key tail ->
signature_initialization key (Seq(signature_word key off value)tail).
Inductive address_initializations:prog 64->Prop:=
| final_signature key tail:key<>strlit "heap_ptr" ->signature_initialization key tail ->
address_initializations(Seq(allocate_global_bytes key 32)tail)
| next_address key hi mid lo tail:key<>strlit "heap_ptr" ->address_initializations tail ->
address_initializations(Seq(allocate_global_bytes key 24)(Seq(fill_system_address key hi mid lo)tail)).
Definition after_address key:prog 64:=match target_suffix key with Seq _ tail=>tail|_=>Skip end.
Lemma installed_address_initializations key:List.In key system_target_globals ->address_initializations(after_address key).
Proof.
intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
repeat first[apply next_address;[discriminate|]|apply final_signature;[discriminate|]|
apply signature_store;[apply N.leb_le;reflexivity|]|apply signature_done].
Qed.
End Qzb0d.

Module Qzb0e.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2c1 Qzd Qzb Qzf Qz9b Qzb0 Qz1d1 Qzfe.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz428.
Import Qz1a0 Qzb0b Qz1e4 Qzb0c Qzb0d Qzc4 Qz96 Qz8e Qzc7.
Lemma signature_range {F} key p plan:signature_initialization key plan ->
forall(s t:state 64 F) ret,code s=guest_table ->FLOOKUP(globals s)key=Some(ValWord p) ->
w2n p+32<=dimword 64 ->evaluate(plan,s)=(Some(panSem.Return ret),t) ->writes_in s t (w2n p)32.
Proof.
intros Shape;induction Shape as[|off value tail Small Steps IH];intros s t ret C Ptr Fit Run.
- exact(return_writes_in s t _ ret _ _ Run).
- assert(Fn:FLOOKUP guest_table(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One)))by(vm_compute;reflexivity).
assert(Off:w2n(p+n2w off)%w=w2n p+off)by(apply frame_slot_offset;lia).
destruct(call_store_range _ _ s t _ _ _ ret (p+n2w off)%w (w2n p)32 Fn C (gas_address_eval s key p off Ptr)
(fun en last rv Ce D E=>st_be64_writes en last _ rv (w2n p)32 Ce D ltac:(lia) ltac:(lia) ltac:(lia) E) Run)as(u & _ & Cu & B & E).
apply(writes_in_trans _ _ _ _ _ B);apply(IH u t ret Cu);[rewrite(proj1 B);exact Ptr|exact Fit|exact E].
Qed.

Theorem suffix_earlier_word {F}plan:address_initializations plan ->
forall(s t:state 64 F)ret cursor cell,code s=guest_table ->heap_ptr_at s cursor ->
w2n cursor<=w2n heap_limit ->w2n cell+8<=w2n cursor ->
evaluate(plan,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros Shape;induction Shape as[key tail Ne Signature|key hi mid lo tail Ne Steps IH];intros s t ret hp cell C Heap Limit Earlier Run.
- destruct(returning_sequence (allocate_global_bytes key 32) _ _ _ _ eq_refl Run)as(u & Alloc & End).
destruct(allocate_global_layout s u key 32 hp C Heap Limit eq_refl Alloc)as(Room & _ & _ & G).
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(signature_range key hp tail Signature u t ret (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C) Ptr ltac:(pose proof(w2n_lt(heap_next hp(n2w 32)));lia) End)as B.
rewrite(proj2 B cell(or_introl Earlier)),(allocation_memory _ _ _ _ C Alloc);reflexivity.
- destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Run)as(u & Alloc & T).
destruct(returning_sequence (fill_system_address key hi mid lo) _ _ _ _ eq_refl T)as(z & Fill & End).
destruct(allocate_global_layout s u key 24 hp C Heap Limit eq_refl Alloc)as(Room & Upper & _ & G).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)as Cu.
assert(Ptr:FLOOKUP(globals u)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(address_call_range u z key hp hi mid lo Cu Ptr ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Fill)as B.
assert(Next:heap_ptr_at z(heap_next hp(n2w 24))).
{ unfold heap_ptr_at;rewrite(proj1 B),G,!FLOOKUP_UPDATE;repeat match goal with |-context[decide ?D]=>destruct(decide D)end;congruence. }
rewrite(IH z t ret _ cell (eq_trans(evaluate_code_invariant _ _ _ _ Fill)Cu) Next Upper ltac:(lia) End),
(proj2 B cell(or_introl Earlier)),(allocation_memory _ _ _ _ C Alloc);reflexivity.
Qed.
End Qzb0e.

Module Qzb0f.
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
Import Qze Qz171 Qz5cc Qz5d1 Qz432 Qz383 ProtectedGlobal Qz382 Qz51c.
Import Qz2ef Qz1e3 Qz9d0 Qz5d2 Qz79e Qz5d5 Qz464 Qz428 Qz8a3 Qz45f Qz463 Qz311.
Import Qzb0b Qzc7 Qza0 Qz9d1 Qzb07 Qzb0a Qzb05 Qzb06 Qz176 Qzba.
Definition address_fill_call key (hi mid lo:word 64):prog 64:=Call(Some(None,None))(strlit "addr_from_words")[Var Global key;Const hi;Const mid;Const lo].
Lemma installed_address_fill key:List.In key system_target_globals ->
exists hi mid lo tail,target_suffix key=Seq(address_fill_call key hi mid lo)tail /\zero_flag(high_address_bytes hi)=n2w 0.
Proof. intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat eexists;reflexivity. Qed.
Theorem fork_target_fill_region {F}(start s t:state 64 F)key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists p hi mid lo tail before after final,
target_suffix key=Seq(address_fill_call key hi mid lo)tail /\zero_flag(high_address_bytes hi)=n2w 0 /\
reached Qz15.entry_call start(target_suffix key)before /\FLOOKUP(globals before)key=Some(ValWord p) /\
evaluate(address_fill_call key hi mid lo,before)=(None,after) /\
reached Qz15.entry_call start tail after /\evaluate(tail,after)=(Some(panSem.Return ret),final) /\memory_globals t=memory_globals final /\(exists cursor,heap_ptr_at before cursor /\ w2n p+24<=w2n cursor<=w2n heap_limit /\aligned 3 p) /\length_bytes after p(n2w 0)(high_address_bytes hi).
Proof.
intros Member M B At Run;pose proof((proj1(forallb_forall _ _)) verify_system_target_allocations key Member)as Check.
unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((Closed & Init) & Stable) & K) & Effects) & Other) & Mark).
pose proof(installed_slot_prefix key Member)as Site;apply Bool.negb_true_iff in Other;assert(Ne:key<>strlit "heap_ptr")by(intro Eq;subst;discriminate Other).
destruct(initializer_target_path _ _ _ Site _ _ _ _ _ At Run)as(u & last & Path & Reach & Body).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Body)as(fin & End & Frame);rewrite Run in End;injection End as <-.
pose proof(source_selected_heap (target_allocation key) Closed Init eq_refl eq_refl eq_refl start u _ M B Mark Reach)as(hp & H & Low & Hi & Al).
pose proof(path_mapped _ _ _ _ M Reach)as Mu.
destruct(returning_sequence (allocate_global_bytes key 24) _ _ _ _ eq_refl Body)as(v & Alloc & Tail).
destruct(allocate_global_layout u v key 24 hp (proj1 Mu) H Hi eq_refl Alloc)as(Room & Limit & _ & G).
pose proof(mapped_preserved _ _ _ _ Alloc Mu)as Mv.
assert(Ptr:FLOOKUP(globals v)key=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
destruct(installed_address_fill key Member)as(hi & mid & lo & tail & Shape & Z).
assert(Before:reached Qz15.entry_call start(target_suffix key)v)by(eapply reached_child;[exact Reach|apply seq_right_run;exact Alloc]).
pose proof Before as Before';rewrite Shape in Tail,Before'.
destruct(returning_sequence (address_fill_call key hi mid lo) tail v last _ eq_refl Tail)as(after & Write & Remaining).
exists hp,hi,mid,lo,tail,v,after,last;split;[exact Shape|split;[exact Z|split;[exact Before|split;[exact Ptr|split;[exact Write|split]]]]].
- eapply reached_child;[exact Before'|apply seq_right_run;exact Write].
- split;[exact Remaining|split;[exact Frame|]].
split.
+ exists(heap_next hp(n2w 24));split;[|split;[lia|exact Al]].
unfold heap_ptr_at;rewrite G,!FLOOKUP_UPDATE;repeat match goal with |-context[decide ?D]=>destruct(decide D)end;congruence.
+ apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
exact(fill_address_call_prefix v after key hp hi mid lo (proj1 Mv) Ptr Al ltac:(pose proof(w2n_lt(heap_next hp(n2w 24)));lia) Write).
Qed.
End Qzb0f.

Module Qzb10.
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
Import Qze Qz171 Qz5cc Qz5d1 Qz432 Qz383 ProtectedGlobal Qz382 Qz51c.
Import Qz2ef Qz1e3 Qz9d0 Qz5d2 Qz79e Qz5d5 Qz464 Qz428 Qz8a3 Qz45f Qz463 Qz311.
Import Qzb0b Qzc7 Qza0 Qz9d1 Qzb07 Qzb0a Qzb05 Qzb06 Qz176 Qzba.
Import Qzb0c Qzb0d Qzb0e Qzb0f Qz545 Qz63c Qz1a0.
Import byte alignment.
Theorem returned_target_prefix {F}(start s t:state 64 F)key ret:
List.In key system_target_globals ->mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start fork_code s ->evaluate(fork_code,s)=(Some(panSem.Return ret),t) ->
exists p hi,FLOOKUP(globals t)key=Some(ValWord p) /\aligned 3 p /\w2n p+4<=dimword 64 /\length_bytes t p(n2w 0)(high_address_bytes hi) /\zero_flag(high_address_bytes hi)=n2w 0.
Proof.
intros K M Base Enter Run;destruct(fork_target_fill_region start s t key ret K M Base Enter Run)
as(p & hi & mid & lo & tail & before & after & fin & Shape & Nonzero & Before & Ptr & Fill & At & End & Frame & (hp & H & (Floor & Limit) & Align) & Bytes).
pose proof(path_code _ _ (proj1 M) _ _ Before)as C.
pose proof(address_call_range before after key p hi mid lo C Ptr ltac:(pose proof(w2n_lt hp);lia) Fill)as Write.
assert(Cursor:heap_ptr_at after hp)by(unfold heap_ptr_at;rewrite(proj1 Write);exact H).
pose proof(installed_address_initializations key K)as ShapeTail;unfold after_address in ShapeTail;rewrite Shape in ShapeTail;cbn iota in ShapeTail.
assert(Eval:evaluate(target_suffix key,before)=(Some(panSem.Return ret),fin)).
{ rewrite Shape,evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Fill;exact End. }
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key K)as Check;unfold verify_target_init in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & Stable) & _) & _) & _).
exists p,hi;split.
- rewrite(f_equal snd Frame:globals t=globals fin),(run_keeps_key _ _ Closed (_,before) C Stable _ _ Eval);exact Ptr.
- split;[exact Align|split;[pose proof(w2n_lt hp);lia|]].
split;[|exact Nonzero];apply(high_prefix_frame after t p hi);[|exact Bytes].
intros i I;set(a:=(p+n2w i)%w).
assert(Low:w2n(byte_align a)+8<=w2n hp).
{ unfold byte_align;rewrite w2n_align;change(w2n a/8*8+8<=w2n hp);unfold a;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(suffix_earlier_word tail ShapeTail after fin ret hp (byte_align a) (path_code _ _ (proj1 M) _ _ At) Cursor Limit Low End)as Kept.
destruct(evaluate_invariants _ _ _ _ Run)as(Dt & _ & Bt & _).
assert(Dom:memaddrs t=memaddrs after)by(rewrite Dt,(reached_domain _ _ _ _ Enter),(reached_domain _ _ _ _ At);reflexivity).
assert(Be:be t=be after)by(rewrite Bt,(Qz63c.reached_byte_order _ _ _ _ Enter),(Qz63c.reached_byte_order _ _ _ _ At);reflexivity).
unfold loaded_byte,mem_load_byte;rewrite Dom,Be,(f_equal fst Frame:memory t=memory fin),Kept;reflexivity.
Qed.

Theorem prefix_lookup_from_word {F}(s t:state 64 F)p hi:
aligned 3 p ->w2n p+4<=dimword 64 ->code t=guest_table ->
memaddrs t=memaddrs s ->be t=be s ->memory t p=memory s p ->
length_bytes s p(n2w 0)(high_address_bytes hi) ->zero_flag(high_address_bytes hi)=n2w 0 ->
installed_index_miss t p.
Proof.
intros Align Fit C Dom Endian Keep Bytes Flag;apply(nonzero_index_prefix t p (high_address_bytes hi) C ltac:(change(4<=18);lia));[|exact Flag].
apply(high_prefix_frame s t p hi);[|exact Bytes];intros i Small.
assert(A:byte_align(p+n2w i)%w=p).
{ apply word_eq_w2n;unfold byte_align;rewrite w2n_align;change(w2n(p+n2w i)%w/8*8=w2n p).
rewrite frame_slot_offset by lia;apply aligned_w2n in Align;change(w2n p mod 8=0)in Align;lia. }
unfold loaded_byte,mem_load_byte;rewrite Dom,Endian,A,Keep;reflexivity.
Qed.
End Qzb10.

Module Qzb11.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz459 Qze Qz1d0 Qz1dd Qzd Qzf Qz1e3 Qz5d2 Qz5d1 Qz5d3 Qz248 Qz15 Qz45f Qz1e Qz1e2 Qz822 Qza0 Qz2c4 Qz20e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzb Qz209 Qz9d3 Qz257 ProtectedGlobal Qz9d5 Qz9d4 Qz9d1 Qzb10 Qzb05 Qz63c.
Local Abbreviation sys:=(function_body guestFn_process_unchecked_system_transaction).
Definition system_fork_return {F}(start last:state 64 F):Prop :=
exists before,
evaluate(fst(split_sequence 13 main_body),set_locals FEMPTY(dec_clock start))=(None,before) /\
evaluate(fork_call,before)=(None,last).




Lemma system_fork_frame_with_prefix {F}(start s:state 64 F):
code start=guest_table ->reached Qz15.entry_call start sys s ->
exists u v ret last,reached Qz15.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
state_frame last=state_frame v /\reached post_fork last sys s /\code last=guest_table /\
system_fork_return start last.
Proof.
intros C Path;destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L]end.
destruct before_system_fork as(Closed & Spine & Shape & Mark).
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(skipped_init_spine _ _ 13 main_body main sys s Closed C Spine Mark More)as(x & Prefix & To).
pose proof(split_sequence_tail 13 main_body main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached Qz15.entry_call start (Seq fork_call post_fork)x)by(eapply reached_trans;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=guest_table)by exact(path_code _ _ C _ _ From).
destruct(reach_first _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ Closed fork_call _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(fork_call,x)=(None,_) |- _=>destruct(returning_local_call x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP guest_table(strlit "fork_init")=Some([],(fork_code,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact Frame|split;[exact Rest|split]]].
* exact(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ From Edge)).
* exists x;split;[exact Prefix|assumption].
Qed.

Lemma system_fork_frame {F}(start s:state 64 F):
code start=guest_table ->reached Qz15.entry_call start sys s ->
exists u v ret last,reached Qz15.entry_call start fork_code u /\evaluate(fork_code,u)=(Some(panSem.Return ret),v) /\
state_frame last=state_frame v /\reached post_fork last sys s /\code last=guest_table.
Proof.
intros Code At.
destruct(system_fork_frame_with_prefix start s Code At)as(u & v & ret & last & Visit & Run & Frame & Path & C & _).
exists u,v,ret,last;exact(conj Visit(conj Run(conj Frame(conj Path C)))).
Qed.
End Qzb11.

Module Qzb12.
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
Import Qz4b1 Qzd9 Qz1d9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Definition system_fields:=match system_constructor with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route system_route_mark system_fields.
Import Qz30c Qz4b8 Qz5d1 Qz9ce Qzb11 Qzb05 Qz9d4 Qz9d3 Qz9d5 Qz9d1 Qz9cb Qz509 Qz9d6 Qz7ca Qz7ad Qz5e2 Qz1e3 Qz2ef Qz50f.
Theorem constructed_system_code_address {F}(start last:state 64 F) msg ptr lower:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start system_route last ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->has_word last(strlit "target")ptr ->
gas_cell last msg 104=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M Last;pose proof(proj1 Map0)as C.
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(route_reaches _ _ _ _ _ Steps)as Reach.
pose proof(path_clock_bound _ _ _ _ Reach)as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:has_word en(strlit "target")ptr).
{ unfold has_word in Last|-*;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map) Steps)in Last;exact Last. }
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape) in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One))) by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Bad;discriminate Bad end.
- lazymatch goal with E:Qz1d0.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L) as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map) as Mu;
destruct(constructed_region st _ _ (proj1 Map) Arena B) as(m & -> & Region) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st) in Rest end.
assert(W:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:has_word entry(strlit "target")ptr)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:Qz9ce.target_fact ptr 104 false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(installed_code_fields ptr entry last m Fact Rest)as(_ & Ml & R & _ & Cell).
unfold has_word in Ml,M;rewrite M in Ml;injection Ml as <-;exact(Cell eq_refl).
Qed.
End Qzb12.

Module Qzb13.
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
Import Qz15 Qzf Qzd Qz1d0 Qz1e Qz2ef Qz9b Qz1a0 Qz84b Qz847 Qz849 Qz848 Qz89e Qz89f Qz9ab Qz9ad Qz9ae Qzc7 Qz1bd Qz822 Qz9aa Qz9a8 Qza0 Qzb Qzb0 Qz7f3 Qz9c9 Qz2c1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9ca Qz818 Qz5bd.
Import Qz1dd Qz1e3 Qz19f Qz81f Qzaf9 Qz9cb Qz350.
Import Qzafa.
Import Qzafb Qzafc Qz9cc.
Import Qz353 Qz351 Qz9cd Qz257 Qz989.
Import Qz9d8 Qz9e8.
Import Qzafd.

Import Qz9db Qz509 Qz4b6 Qz1e2.

Import Qz641 Qz1df Qzb12 Qz4b1 Qz9c Qz9d Qz8e.
Fixpoint record_store_prefix (key:mlstring)(size:N)(steps:nat)(p:prog 64):option(prog 64):=
match steps with
| O=>Some p
| S n=>match p with Seq(Store addr _) b=>
match b,fixed_offset key addr with
|Store _ _,_=>None
|_,Some off=>if off <? size then record_store_prefix key size n b else None
|_,_=>None end
| _=>None end end.
Lemma record_store_prefix_sound {F} key size n p q:
record_store_prefix key size n p=Some q ->forall (s last:state 64 F) base rest target,
mapped s ->has_word s key base ->w2n base+size<=dimword 64 ->
follows_route(List.repeat seq_second n++rest)p s target last ->
exists u,reached p s q u /\follows_route rest q u target last /\locals u=locals s /\globals u=globals s /\be u=be s /\
forall a,w2n a<w2n base ->memory u a=memory s a.
Proof.
revert p;induction n as[|n IH];intros p Check s last base rest target M K Fit Path.
- injection Check as <-;exists s;split;[apply reached_root|auto 8].
- destruct p;try discriminate Check;destruct p1;try discriminate Check.
lazymatch type of Check with context[fixed_offset _ ?addr]=>idtac end || cbn[record_store_prefix]in Check.
lazymatch type of Check with context[fixed_offset _ ?addr]=>destruct(fixed_offset key addr)as[off|]eqn:Off end.
all:assert(Ne:forall a v,p2<>Store a v)by(destruct p2;intros;discriminate).
2:destruct p2;discriminate Check.
assert(Red: (if off <? size then record_store_prefix key size n p2 else None)=Some q)by(destruct p2;exact Check || discriminate).
destruct(off <? size)eqn:Sm in Red;[apply N.ltb_lt in Sm|discriminate].
destruct Path as(b & z & [= <-] & Edge & Tail);inversion Edge;subst;[exfalso;eapply Ne;reflexivity|].
lazymatch goal with E:evaluate(Store ?a ?e,s)=(None,z) |- _=>
pose proof(store_keeps_bindings _ _ _ _ E)as(L & G);pose proof(evaluate_invariants _ _ _ _ E)as(_ & _ & Byte & _);
pose proof(record_store key size a e off Off Sm F s z None base)as Keep;
destruct(IH _ Red z last base rest target (mapped_preserved _ _ _ _ E M)
ltac:(unfold has_word;rewrite L;exact K) Fit Tail)as(u & Here & End & Loc & Glob & Endian & Mem);
exists u;split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact Here]|];
split;[exact End|split;[congruence|split;[congruence|split;[congruence|intros x Low;rewrite(Mem x Low);exact(proj1(Keep x M K Fit Low E))]]]] end.
Qed.
Example system_environment_store_check:record_store_prefix(strlit "te")200 5 system_environment_setup=Some system_constructor.
Proof. reflexivity. Qed.
Definition system_address_table_binding:=match record_store_prefix(strlit "m")176 12 Qzb12.system_fields with Some q=>q|None=>Skip end.
Example system_message_store_check:record_store_prefix(strlit "m")176 12 Qzb12.system_fields=Some system_address_table_binding.
Proof. reflexivity. Qed.

Import Qzb01.
End Qzb13.

Module Qzb14.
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
Import Qz15 Qzf Qzd Qz1d0 Qz1e Qz2ef Qz9b Qz1a0 Qz84b Qz847 Qz849 Qz848 Qz89e Qz89f Qz9ab Qz9ad Qz9ae Qzc7 Qz1bd Qz822 Qz9aa Qz9a8 Qza0 Qzb Qzb0 Qz7f3 Qz9c9 Qz2c1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9ca Qz818 Qz5bd.
Import Qz1dd Qz1e3 Qz19f Qz81f Qzaf9 Qz9cb Qz350.
Import Qzafa.
Import Qzafb Qzafc Qz9cc.
Import Qz353 Qz351 Qz9cd Qz257 Qz989.
Import Qz9d8 Qz9e8.
Import Qzafd.

Import Qzb01 Qz9dc Qz9db Qz509 Qz4b6 Qz1e2.
Definition after_environment_route:=List.tl path_after_ext.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Example environment_route_to_output:unique_route(binding_tail::after_environment_route)system_route_mark system_environment_bind system_route.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qzb14.

Module Qzb15.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz15 Qz1e Qz9a8 Qz847 Qz848 Qz81f Qz525 Qz1a0 Qz9b Qza0 Qz1bd Qzb Qz819 Qz81b Qz96 Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz7f3 Qz5be Qz51e Qz818 Qz5c7 Qz1c0 Qz7e9 Qz7e7 Qz5bd.
Lemma packet_before_arrays {F}(s:state 64 F)out sp fp tab ks ns ord pos size stride cap:
insertion_table_layout s tab ks ns ord pos size stride cap ->w2n out+96<=w2n tab ->
packet_excludes_arrays out sp fp ks ns ord stride cap.
Proof.
intros ((Lo & Ns & _) & Keys & Nodes & _) Before a Cell.
change(a=(out+n2w 80)%w \/a=(out+n2w 88)%w)in Cell.
destruct Cell as[->| ->];unfold outside_array;rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);repeat split;left;lia.
Qed.

Lemma created_table_after_packet {F}(s:state 64 F) out sp fp tab stop size stride:
created_table s tab stop size stride ->w2n out+96<=w2n tab ->
destination_table_layout s out sp fp stop tab.
Proof.
intros(_ & _ & Bounds & ks & ns & ord & half & Lay & Head & Empty & Min & _) Before.
exists ks,ns,ord,(n2w 0),size,stride,(2*half),(n2w 1).
split;[lia|split;[lia|split;[right;lia|split]]].
- exact(packet_before_arrays s out sp fp tab ks ns ord (n2w 0) size stride (2*half) Lay Before).
- left;split;[exact Empty|split;[exact Head|split;[change(1<=2*half);lia|split;[change(0<2*half);lia|exact Lay]]]].
Qed.
End Qzb15.

Module Qzb16.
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
Import Qz4b1 Qzd9 Qz1d9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b8.
Import Qz4c7.
Import extra.
Import Qzb15 Qz847 Qz7f3 Qza0 Qz509.
Definition warm_tail:=let fix skip_stores(p:prog 64):prog 64:=match p with Seq(Store _ _)q=>skip_stores q|DecCall _ _ _ _ q=>q|_=>Skip end in skip_stores system_fields.
Definition warm_steps:=spine_route system_route_mark warm_tail.
Definition warm_result {F}(last:state 64 F) msg:=exists u tab stop,
mapped u /\has_word u(strlit "aa")tab /\sourceBase<=w2n tab /\w2n msg+176<=w2n tab /\created_table u tab stop 20 24 /\
destination_table_layout u (msg+n2w 48)%w(n2w 0)(n2w 0)stop tab /\follows_route warm_steps warm_tail u system_route last.
Definition warm_phase {F} ds p:=forall(s last:state 64 F) msg,mapped s ->allocated_region s msg ->
follows_route ds p s system_route last ->warm_result last msg.
Lemma warm_prefix_store {F} e v ds b:Store e v<>b ->@warm_phase F ds b ->
@warm_phase F (seq_second::ds)(Seq(Store e v)b).
Proof.
intros Ne More s last msg M A (q & u & [= <-] & Edge & Tail);inversion Edge;subst;[congruence|].
match goal with E:evaluate(Store _ _,_)=(None,_) |- _=>exact(More _ _ msg (mapped_preserved _ _ _ _ E M)(region_globals _ _ _ (proj2(store_keeps_bindings _ _ _ _ E)) A) Tail)end.
Qed.
Lemma warm_binding {F}:@warm_phase F (binding_tail::warm_steps)(DecCall(strlit "aa")One(strlit "htab_new")(constructor_operands 20 4)warm_tail).
Proof.
intros s last msg Map (tab & fp & sp & Ptr & Ord & End)(q & u & [= <-] & Edge & Rest).
pose proof(proj1 Ptr)as Hp;destruct Ord as(Low & Hi & _ & _ & _ & Al & _).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:Qz1d0.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),?fin) |- _=>
destruct E as(vs & Args & Look & _);cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-;
unfold lookup_code in Look;rewrite(proj1 Map),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];
lazymatch type of B with evaluate(_,?ent)=_=>destruct(returned_record_constructor ent fin tab 20 24 4 _ Map Hp Low Hi Al eq_refl eq_refl eq_refl B)as(-> & stop & New)end;
lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,tab,stop;split;[exact(mapped_preserved _ _ _ _ B Map)|];split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Low|];split;[exact End|split;[exact New|split;[apply created_table_after_packet with(size:=20)(stride:=24);[exact New|rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia]|exact Rest]]]]end end.
Qed.
Theorem system_fields_warm_table {F}:@warm_phase F system_field_steps system_fields.
Proof. repeat (apply warm_prefix_store;[discriminate|]);apply warm_binding. Qed.

Import Qz9e7 Qz26 Qz50f Qz30c Qz34e Qz9e6 Qz45f Qz9d6 Qz7ca Qz7ad Qz351 Qz2ef Qz306.
Import SourceSemantics.
Theorem reached_system_warm_table input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached Qz15.entry_call start system_route last ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock last ->has_word last(strlit "m")msg ->warm_result last msg.
Proof.
intros D start Site U P Time M.
assert(Map0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(proj1 Map0)as C.
destruct(recover_route _ _ _ _ _ _ system_constructor_route C Site)as(en & At & Steps).
pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Steps))as Order.
pose proof(paired_earlier_constructors start lower Map0 B U P _ en (or_introl eq_refl) At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
rewrite(proj1 system_fields_shape),(proj2 system_fields_shape)in Steps.
destruct Steps as(q & u & [= <-] & New & Rest).
assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:Qz1d0.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Map) Fn L)as Eq;rewrite Eq in B;
pose proof(mapped_preserved _ _ _ _ B Map)as Mu;destruct(fresh_flag_region st _ _ (proj1 Map) Arena B)as(m & -> & Region & Zero) end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in * end.
assert(W:has_word entry(strlit "m")m)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold has_word in M;rewrite(lexical_slot _ _ _ _ (strlit "m") entry last message_flag_route ltac:(vm_compute;reflexivity) (proj1 Mu) Rest)in M.
unfold has_word in W;rewrite W in M;injection M as <-.
exact(system_fields_warm_table entry last m Mu Region Rest).
Qed.
Import Qz820 Qz848 Qz1bd Qz1a0 Qzb0.
Definition warm_storage_binding:=match warm_tail with Seq _ q=>q|_=>Skip end.
Definition warm_storage_steps:=spine_route system_route_mark warm_storage_binding.
Lemma warm_publish_shape:warm_tail=Seq(Store(increment(strlit "m")(n2w 152))(Var Local(strlit "aa")))warm_storage_binding /\warm_steps=seq_second::warm_storage_steps.
Proof. split;reflexivity. Qed.
Example warm_publication_route:unique_route warm_steps system_route_mark warm_tail system_route.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma published_system_warm_table {F}(last:state 64 F) msg:
warm_result last msg ->has_word last(strlit "m")msg ->
exists next tab stop,mapped next /\has_word next(strlit "m")msg /\leaf_table_slot next msg 152 tab /\sourceBase<=w2n tab /\w2n msg+176<=w2n tab /\
created_table next tab stop 20 24 /\follows_route warm_storage_steps warm_storage_binding next system_route last.
Proof.
intros(u & tab & stop & M & Aa & Base & Low & Created & Layout & Route) Bound.
assert(Msg:has_word u(strlit "m")msg).
{ unfold has_word in *;rewrite <-(lexical_slot _ _ _ _ (strlit "m") u last warm_publication_route ltac:(vm_compute;reflexivity) (proj1 M) Route);exact Bound. }
rewrite(proj1 warm_publish_shape),(proj2 warm_publish_shape)in Route.
destruct Route as(q & next & [= <-] & Edge & Tail);inversion Edge;subst;try discriminate.
match goal with E:evaluate(Store _ _,u)=(None,_) |- _=>rename E into W end.
destruct(stored_scalar u next _ (Var Local(strlit "aa")) _ (panSem.Word tab) (increment_eval u _ msg(n2w 152) Msg) Aa W)as(Access & Store & Other).
pose proof(proj1(evaluate_invariants _ _ _ _ W))as Dom;destruct Created as(H & Al & Size & Empty).
exists next,tab,stop;split;[exact(mapped_preserved _ _ _ _ W M)|split;[unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ W));exact Msg|]]. split;[split;[rewrite Dom;exact Access|exact Store]|split;[exact Base|];split;[exact Low|split;[|exact Tail]]].
split;[unfold heap_ptr_at;rewrite(proj2(store_keeps_bindings _ _ _ _ W));exact H|split;[exact Al|split;[exact Size|]]].
apply(empty_header_transport u next stop stop tab _ _ _ Empty (N.le_refl _) Dom).
intros off Small;unfold gas_cell;apply Other;intro Eq;apply(f_equal w2n)in Eq.
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
End Qzb16.

Module Qzb17.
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
Import Qz4b1 Qzd9 Qz1d9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b8.
Import Qz4c7.
Import extra.
Import Qzb15 Qz847 Qz7f3 Qza0 Qz509.
Import alignment.
Import Qzb16 Qz820 Qz848 Qz1bd Qz1a0 Qzb0 Qz7da Qz81f.
Definition warm_final_fields:=match warm_storage_binding with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition warm_final_steps:=spine_route system_route_mark warm_final_fields.
Lemma storage_constructor_shape:warm_storage_binding=DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 4)warm_final_fields /\warm_storage_steps=binding_tail::warm_final_steps.
Proof. split;reflexivity. Qed.

Definition warm_owner {F}(s:state 64 F) msg tab hp:=
mapped s /\has_word s(strlit "m")msg /\leaf_table_slot s msg 152 tab /\w2n msg+176<=w2n tab /\created_table s tab hp 20 24.
Lemma warm_owner_transport {F}(s t:state 64 F) msg tab old stop:
warm_owner s msg tab old ->mapped t ->has_word t(strlit "m")msg ->heap_ptr_at t stop ->aligned 3 stop ->
w2n old<=w2n stop<=w2n heap_limit ->memaddrs t=memaddrs s ->
(forall a,w2n a+8<=w2n old ->(a=(msg+n2w 152)%w \/ w2n tab<=w2n a) ->memory t a=memory s a) ->
warm_owner t msg tab stop.
Proof.
intros(_ & _ & (D & Field) & Low & _ & _ & Room & Empty) M Msg Heap Al Grow Dom Keep.
split;[exact M|split;[exact Msg|split;[split;[rewrite Dom;exact D|unfold gas_cell in *;rewrite Keep;[exact Field|rewrite frame_slot_offset by(pose proof(w2n_lt old);lia);lia|auto]]|split;[exact Low|]]]].
split;[exact Heap|split;[exact Al|split;[lia|]]];apply(empty_header_transport s t old stop tab _ _ _ Empty ltac:(lia) Dom).
intros off O;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt old);lia);[lia|right;lia].
Qed.

Lemma warm_owner_after_storage {F}(s last:state 64 F) msg tab hp:
warm_owner s msg tab hp ->sourceBase<=w2n tab ->
follows_route warm_storage_steps warm_storage_binding s system_route last ->
exists u stop, warm_owner u msg tab stop /\has_word u(strlit "ak")hp /\w2n hp+88<=w2n stop /\follows_route warm_final_steps warm_final_fields u system_route last.
Proof.
intros Own Low Route;pose proof Own as(M & Msg & Field & Before & Heap & Al & Room & Empty).
rewrite(proj1 storage_constructor_shape),(proj2 storage_constructor_shape)in Route.
destruct Route as(q & u & [= <-] & Edge & Rest).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:Qz1d0.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?fin) |- _=>
destruct E as(vs & Args & Look & _);cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-;
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];
lazymatch type of B with evaluate(_,?ent)=_=>destruct(returned_record_constructor ent fin hp 52 56 4 _ M Heap ltac:(lia) (proj2 Room) Al eq_refl eq_refl eq_refl B)as(-> & stop & H & Align & Range & New);
lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,stop;split;[|split;[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj (proj1 Range) Rest)]];
apply(warm_owner_transport s u msg tab hp stop Own (mapped_preserved _ _ _ _ B M));[unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg|exact H|exact Align|lia|exact(proj1(evaluate_invariants _ _ _ _ B))|intros a Bound _;exact(fresh_table_keeps_cell ent fin hp _ a M Heap (proj2 Room) Bound B)]end end end.
Qed.
Definition before_system_message:=Seq Skip system_route.
Lemma warm_final_shape:warm_final_fields=Seq(Store(increment(strlit "m")(n2w 160))(Var Local(strlit "ak")))before_system_message /\warm_final_steps=[seq_second;seq_second].
Proof. split;reflexivity. Qed.
Lemma warm_owner_at_wrapper {F}(s last:state 64 F) msg tab hp ak:
warm_owner s msg tab hp ->has_word s(strlit "ak")ak ->
follows_route warm_final_steps warm_final_fields s system_route last ->
warm_owner last msg tab hp /\leaf_table_slot last msg 160 ak.
Proof.
intros Own Ak Route;pose proof Own as(M & Msg & _ & Low & H & Al & Room & _).
rewrite(proj1 warm_final_shape),(proj2 warm_final_shape)in Route.
destruct Route as(q & u & [= <-] & E & q2 & z & [= <-] & Sk & _ & <-).
inversion Sk;subst;try discriminate.
match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as <- end.
inversion E;subst;try discriminate.
match goal with S:evaluate(Store _ _,_)=(None,_) |- _=>rename S into W end.
destruct(store_keeps_bindings _ _ _ _ W)as(L & G).
destruct(stored_scalar s _ _ (Var Local(strlit "ak")) _ (panSem.Word ak)(increment_eval s _ msg(n2w 160)Msg) Ak W)as(Access & Written & Same).
split;[|split;[rewrite(proj1(evaluate_invariants _ _ _ _ W));exact Access|exact Written]].
eapply(warm_owner_transport s _ msg tab hp hp Own (mapped_preserved _ _ _ _ W M));[unfold has_word;rewrite L;exact Msg|unfold heap_ptr_at;rewrite G;exact H|exact Al|lia|exact(proj1(evaluate_invariants _ _ _ _ W))|].
intros a Bound Case;apply Same;intro Eq;subst a;destruct Case as[Eq|Above].
- apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- rewrite frame_slot_offset in Above by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import Qz7ca Qz7ad Qz30c.
Import SourceSemantics.
End Qzb17.

Module Qzb18.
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
Definition ordinary_heap_site(p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "m")&&bool_decide(f=strlit "msg_new")
|Seq panLang.Skip(DecCall k _ _ _ _)=>bool_decide(k=strlit "empty")
|Seq(panLang.Call _ f (Var Local k::_)) _=>bool_decide(k=strlit "aa")&&bool_decide(f=strlit "htab_set")
|_=>false end.


Example ordinary_init_exclusion:forallb(excluded_entry ordinary_heap_site init_only)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qzb18.

Module Qzb19.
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
Import Qz4b1 Qz1d9 Qz128.
Import Qz9d Qz1a0 Qz354 Qz355 Qz99 Qz9c Qzd9 Qz9b.
Local Opaque evaluate guest_table.
Theorem new_ordinary_message {F}(s t:state 64 F) ret:code s=guest_table ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
exists te,heap_ptr_at s te /\ret=ValWord te /\heap_ptr_at t(heap_next te(n2w 176)) /\
(w2n te<=w2n heap_limit ->w2n te+176<=w2n(heap_next te(n2w 176))).
Proof.
intros C E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 176) val C eq_refl B) as(m & Hp & Space & Lim & -> & Mem & G) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(M:has_word entry(strlit "m")m) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body) as(args & p & ls2 & rt2 & val & z & A & L2 & Clear & End).
cbn [extra.OPT_MMAP eval] in A;rewrite M in A;injection A as <-.
pose proof(returned_expression _ _ _ _ End) as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret) in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last;exists m;split;[exact Hp|split;[reflexivity|split;[|exact Space]]].
assert(Ce:code entry=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ B) C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(memzero_keeps_globals st z _ Ce Clear) as Gz end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next m(n2w 176))));rewrite Gz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(heap_next m(n2w 176))));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Import Qz197 Qz4b6 Qz509 Qz50a Qz2e3 Qz50b Qz5e2 Qzb18 Qz5e3 Qz2ef.
End Qzb19.

Module Qzb1a.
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
Import Qz15 Qzf Qzd Qz1d0 Qz1e Qz2ef Qz9b Qz1a0 Qz84b Qz847 Qz849 Qz848 Qz89e Qz89f Qz9ab Qz9ad Qz9ae Qzc7 Qz1bd Qz822 Qz9aa Qz9a8 Qza0 Qzb Qzb0 Qz7f3 Qz9c9 Qz2c1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9ca Qz818 Qz5bd.
Import Qz1dd Qz1e3 Qz19f Qz81f Qzaf9 Qz9cb Qz350.
Import Qzafa.
Import Qzafb Qzafc Qz9cc.
Import Qz353 Qz351 Qz9cd Qz257 Qz989.
Import Qz9d8 Qz9e8.
Import Qzafd.

Import Qzb01 Qz9dc Qz9db Qz509 Qz4b6 Qz1e2.

Import Qzb13 Qzb12 Qzb14 Qz5f7 Qz5dc.
Import Qz432 Qz5ca.
Import Qzb19 Qz4b0 Qz99.
Lemma message_allocation_fits {F}(s t:state 64 F)te ret:
code s=guest_table ->heap_ptr_at s te ->w2n te<=scratchStart ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->
w2n te+176<=w2n(heap_next te(n2w 176))<=scratchStart.
Proof.
intros C Hp Hi Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 176) val C eq_refl B) as(p & Old & Space & Lim & _) end.
change(heap_ptr_at s p)in Old;unfold heap_ptr_at in Old,Hp;rewrite Hp in Old;injection Old as <-.
exact(conj(Space Hi)Lim).
Qed.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Definition after_message_fields:=List.skipn 12 Qzb12.system_field_steps.
End Qzb1a.

Module Qzb1b.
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
Import Qz15 Qzf Qzd Qz1d0 Qz1e Qz2ef Qz9b Qz1a0 Qz84b Qz847 Qz849 Qz848 Qz89e Qz89f Qz9ab Qz9ad Qz9ae Qzc7 Qz1bd Qz822 Qz9aa Qz9a8 Qza0 Qzb Qzb0 Qz7f3 Qz9c9 Qz2c1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz9ca Qz818 Qz5bd.
Import Qz1dd Qz1e3 Qz19f Qz81f Qzaf9 Qz9cb Qz350.
Import Qzafa.
Import Qzafb Qzafc Qz9cc.
Import Qz353 Qz351 Qz9cd Qz989.
Import Qz9d8 Qz9e8.
Import Qzafd.

Import Qzb01 Qz9dc Qz9db Qz509 Qz4b6 Qz1e2.

Import Qzb13 Qzb12 Qzb14 Qz5f7 Qz5dc.

Import Qz7da Qz508 Qz432 Qz641 Qz1df Qz9d Qz257 Qzb00 Qz9c Qzb16 Qzb17 Qz8e Qz34e.
Import Qz348 Qz2c4 Qz4b2 Qzaf Qzb1a.
Definition preserves_transaction_pointer f:=negb(existsb(fun n=>bool_decide(f=strlit n))["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";"verify_stateless_new_payload"]).
Example message_transaction_pointer:
forallb(Qz257.entry_ok(strlit "ts")preserves_transaction_pointer)(functions guestAst)=true /\
keeps_key(strlit "ts")preserves_transaction_pointer message_wrapper=true.
Proof. vm_compute;split;reflexivity. Qed.

Lemma reached_byte_order {F} root (start:state 64 F) p s:reached root start p s ->be s=be start.
Proof.
intros R;induction R;[reflexivity|rewrite <-IHR;destruct H;try reflexivity].
all:match goal with E:evaluate(_,?s)=(_,?t) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E)))) end.
Qed.
End Qzb1b.

Module Qzb1c.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Import Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz3b4 Qz86b Qza8c Qz3ab.

Import Qz3b3 Qz3b2 Qza8d Qz754 Qz343 Qz171 Qzc7 Qz1c6 Qz942.
Import Qza90 Qza91 Qzab9 Qzacb Qzab8 Qzf3.
Import Qzaf5 Qzaf8 Qzaf6 Qz94a Qz911 Qz913 Qzadc Qzb1b Qz209 Qza8f Qz2fb.
Theorem stored_insert_extension {F}(start s t:state 64 F)h hp live kinds hdr node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->retained_suffix_update start h hdr ->reached Qz15.entry_call start insert_extension s ->
split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->split_buffer s h hp live kinds key len ->
has_word s(strlit "node")node ->leaf_row_keys s key len level ptr size ->has_word s(strlit "go")(n2w 0) ->
w2n level<=w2n len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(insert_extension,s)=(None,t) ->
(exists r tag,has_word t(strlit "r")r /\has_word t(strlit "go")(n2w 0) /\retained_path_root s t h hp live kinds r tag /\sponge_block_table t hdr) \/
(let slot:=(node+n2w 48)%w in let child:=theWord(memory s slot)in has_word t(strlit "r")node /\has_word t(strlit "go")(n2w 1) /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\live_child live child /\memory t=memory s /\globals t=globals s).
Proof.
intros M B Suffix At Pool In Kind Buf N (K & Len & Lv & P & V) Off Bound Low T E.
destruct(reached_extension_arms start s t node key level len M At N K Lv Len Bound E)as(en & fin & seg & sl & pl & Site & Run & _ & Mem & Gl & RetMem & RetGl & Keep & Exit & Se & Sl & Pl & Seg & Size & A & Blen).
assert(D:memaddrs en=memaddrs s)by(rewrite(reached_domain _ _ _ _ Site),(reached_domain _ _ _ _ At);reflexivity).
assert(BE:be en=be s)by(rewrite(Qzb1b.reached_byte_order _ _ _ _ Site),(Qzb1b.reached_byte_order _ _ _ _ At);reflexivity).
destruct(split_read_frame s en h hp live kinds Mem Gl D BE)as(Pen & Ben).
assert(Te:sponge_block_table en hdr)by(apply(sponge_block_table_frame s en hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
assert(Ne:has_word en(strlit "node")node)by(apply Keep;[repeat split;discriminate|exact N]).
pose proof(evaluate_invariants _ _ _ _ E)as(Dt & _ & Bt & _);pose proof(evaluate_invariants _ _ _ _ Run)as(Df & _ & Bf & _).
assert(D2:memaddrs t=memaddrs fin)by(congruence);assert(B2:be t=be fin)by(congruence).
destruct(bool_decide(pl=sl))eqn:Choice in Site,Run.
- destruct(stored_matched_extension en fin h hp live kinds hdr node (path_code _ _(proj1 M)_ _ Site)(Pen Pool)Te In Kind Ne Run)as(_ & _ & _ & R & On & Ns & Nc & Valid & _ & M1 & G1).
rewrite Mem in Nc,Valid;right;cbv zeta;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|exact On]|split;[apply Exit;[repeat split;discriminate|exact Ns]|split;[apply Exit;[repeat split;discriminate|exact Nc]|split;[exact Valid|split;congruence]]]]].
- assert(Short:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[Eq|Diff];[assert(pl=sl)by(rewrite <-(n2w_w2n pl),<-(n2w_w2n sl),Eq;reflexivity);subst pl;assert(bool_decide(sl=sl)=true)by(apply bool_decide_spec;reflexivity);congruence|lia]).
destruct(retained_extension_mismatch start en fin h hp live kinds hdr node key len level seg sl pl ptr size M B Suffix Site(Pen Pool)In Kind(Ben _ _ Buf)Te Low Ne
(Keep (strlit "key") _ ltac:(repeat split;discriminate) K)(Keep (strlit "level") _ ltac:(repeat split;discriminate) Lv)(Keep (strlit "klen") _ ltac:(repeat split;discriminate) Len)
(Keep (strlit "vptr") _ ltac:(repeat split;discriminate) P)(Keep (strlit "vlen") _ ltac:(repeat split;discriminate) V) Se Sl Pl ltac:(rewrite Mem;exact Seg) ltac:(rewrite Mem;exact Size) Bound Short Blen Run)as(r & tag & R & (nh & more & ks & Pf & Hit & Kr & Grow & Buff) & Tf).
destruct(split_read_frame fin t h nh more ks RetMem RetGl D2 B2)as(Pt & Bt2).
left;exists r,tag;split;[apply Exit;[repeat split;discriminate|exact R]|split;[apply Exit;[repeat split;discriminate|unfold has_word;rewrite(framed_sound(strlit "go")extension_mismatch eq_refl _ _ _ Run I);apply Keep;[repeat split;discriminate|exact Off]]|split]].
+ exists nh,more,ks;split;[exact(Pt Pf)|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bt2 _ _(Buff _ _(Ben _ _ H)))]]]].
+ apply(sponge_block_table_frame fin t hdr hdr Tf(N.le_refl _));[rewrite RetGl;reflexivity|exact D2|intros;rewrite RetMem;reflexivity].
Qed.
End Qzb1c.

Module Qzb1d.
Import Qza3a.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz8f1 Qzd9.
Import Qz93a Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Import Qza40 Qza02.
Import Qza41 Qz8c2 Qz918.
Import Qz925 Qz926 Qz7ca Qza68 Qza70 Qza6d Qz8ce Qz8cf Qza67 Qz8b7 Qz8e8 Qz7d9.
Import Qza71 Qz898.
Import Qza72 Qza7e.
Import Qza7f Qza80.

Import Qz3b4 Qz86b Qza8c Qz3ab.

Import Qz3b3 Qz3b2 Qza8d Qz754 Qz343 Qz171 Qzc7 Qz1c6 Qz942.
Import Qza90 Qza91 Qzab9 Qzacb Qzab8 Qzf3.
Import Qz916 Qz93b Qz936 Qz434 Qza85 Qz90c.
Lemma suffix_nibble_index {F}(s:state 64 F)h hp live kinds key len pl name:
split_buffer s h hp live kinds key len ->w2n pl<w2n len ->has_word s name key ->has_word s(strlit "pl")pl ->
exists i,i<16 /\eval s(suffix_byte name)=Some(ValWord(n2w i)).
Proof.
intros Buf Less K L;pose proof(proj2(separated_nibble_data s h hp live kinds key len Buf) _ Less)as Byte;rewrite n2w_w2n in Byte.
destruct(small_nibble_index s (key+pl)%w Byte)as(i & Range & V);exists i;split;[exact Range|].
unfold suffix_byte;rewrite(loaded_address_byte _ _ (key+pl)%w);[exact V|cbn[eval extra.OPT_MMAP];rewrite K,L;cbn;rewrite(proj1 WORD_ADD_0);reflexivity].
Qed.
Theorem framed_stored_split_edge (track:bool) {F}(s t:state 64 F)h hp live kinds hdr br child i idx name:
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->live_child live child ->(index_table_frame track) s hdr ->w2n hdr<=w2n h ->
i<16 ->eval s idx=Some(ValWord(n2w i)) ->has_word s(strlit "br")br ->has_word s name child ->evaluate(split_edge idx name,s)=(None,t) ->
split_path_pool t h hp live kinds /\(index_table_frame track) t hdr /\(forall k l,split_buffer s h hp live kinds k l ->split_buffer t h hp live kinds k l) /\locals t=locals s.
Proof.
intros P In Kind V T Low Small I Br Ch E.
set(addr:=Op asm.Add[Var Local(strlit "br");panLang.Const(n2w 32);Panop Mul[idx;panLang.Const(n2w 8)]]).
assert(A:eval s addr=Some(ValWord(slot_address br i))).
{ unfold addr;cbn[eval extra.OPT_MMAP];rewrite Br,I;change(Some(ValWord(br+(n2w 32+((n2w i*n2w 8)+n2w 0)))%w)=Some(ValWord(slot_address br i)));rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(pool_branch_attachment s t h hp live kinds br i child addr(Var Local name)P In Kind Small V A Ch E)as(Pt & Buf).
destruct(stored_word s t addr(Var Local name)(slot_address br i)child A Ch E)as(_ & _ & Away);destruct(store_keeps_bindings _ _ _ _ E)as(Loc & Gl).
pose proof P as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Above & _ & Blocks & _);pose proof(proj1 Blocks br In)as Fit;rewrite Kind in Fit;cbn[trie_block_bytes]in Fit;specialize(Above br In).
split;[exact Pt|split;[apply((transport_index_table_frame track) s t hdr hdr T(N.le_refl _));[rewrite Gl;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ E))|intros a _ Cap;apply Away;intros ->;unfold slot_address in Cap;rewrite frame_slot_offset in Cap by(pose proof(w2n_lt hp);lia);lia]|exact(conj Buf Loc)]].
Qed.
Definition stored_split_edge {F} := @framed_stored_split_edge true F.
End Qzb1d.

Module Qzb1e.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz61d Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz916.
Import Qz918 Qzb1d Qzaae Qza3f Qz940 Qza8f Qz8e9 Qz936 Qza02.
Theorem retained_old_suffix_wrap {F}(start s t:state 64 F)h hp live kinds hdr br child seg sl pl:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start split_old_wrap s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->live_child live child ->split_buffer s h hp live kinds seg sl ->
w2n pl<w2n sl ->w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "br")br ->has_word s(strlit "child")child ->
has_word s(strlit "seg")seg ->has_word s(strlit "sal")(sl-pl)%w ->has_word s(strlit "pl")pl ->
evaluate(split_old_wrap,s)=(None,t) ->retained_path_root s t h hp live kinds br branch_block /\sponge_block_table t hdr.
Proof.
intros M B At Pool Live Kind Valid Buf Fit Low Tab Br Ch Seg Sal Pl Run.
let q:=eval hnf in split_old_wrap in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es) end.
change(evaluate(DecCall(strlit "ex")One(strlit "node_new_ext")args (split_edge (suffix_byte(strlit "seg"))(strlit "ex")),s)=(None,t)) in Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run) as(vs & pc & ls & rt & val & u & fin & Args & Look & Enter & Alloc & _ & Site & Store & ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Seg,Pl,Sal,Ch in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_ext")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"child"],(function_body guestFn_node_new_ext,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in * end.
set(off:=(pl+n2w 1)%w).
assert(Suf:split_buffer s h hp live kinds(seg+off)%w(sl-off)%w).
{ apply(split_buffer_suffix _ _ _ _ _ _ _ _ Buf);unfold off;rewrite frame_slot_offset by(pose proof(w2n_lt sl);lia);lia. }
assert(Args':has_word en(strlit "nib")(seg+off)%w /\has_word en(strlit "nlen")(sl-off)%w /\has_word en(strlit "child")child).
{ unfold en,off,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(sl-(pl+n2w 1))%w with((sl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N & L & C).
pose proof(split_extension_table start en u h hp live kinds (seg+off)%w(sl-off)%w child val hdr M B Enter Pool Suf N L C Valid Low Tab Alloc)as Tu.
destruct(split_allocated_extension start en u h hp live kinds (seg+off)%w(sl-off)%w child val M B Enter Pool Suf N L C Valid Alloc)as(-> & Pu & Bu).
destruct(retained_fresh_root en u h hp live kinds _ extension_block Pool Pu Bu)as(nh & more & ks & P2 & Fresh & _ & Grow & Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Loc:has_word after(strlit "br")br /\has_word after(strlit "ex")hp /\has_word after(strlit "seg")seg /\has_word after(strlit "pl")pl)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2 & Ex & Seg2 & Pl2);destruct(Grow br Live)as(B2 & K2);rewrite Kind in K2.
destruct(suffix_nibble_index after h nh more ks seg sl pl(strlit "seg")(Keep _ _ Buf)Fit Seg2 Pl2)as(i & Small & Idx).
destruct(stored_split_edge after fin h nh more ks hdr br hp i(suffix_byte(strlit "seg"))(strlit "ex")P2 B2 K2(or_intror Fresh)Tu Low Small Idx Br2 Ex Store)as(Pf & Tf & Last & _).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End Qzb1e.

Module Qzb1f.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz61d Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz916.
Import Qz918 Qzb1d Qzaae Qza3f Qz940 Qza8f Qz8e9 Qz936 Qza02.
Import Qza87 Qz93a.
Theorem retained_new_suffix_leaf {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl i ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start split_leaf_bind s ->
split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->split_buffer s h hp live kinds rk rl ->
w2n pl<w2n rl ->i<16 ->w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "br")br ->has_word s(strlit "idx")(n2w i) ->
has_word s(strlit "rk")rk ->has_word s(strlit "kal")(rl-pl)%w ->has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(split_leaf_bind,s)=(None,t) ->retained_path_root s t h hp live kinds br branch_block /\sponge_block_table t hdr.
Proof.
intros M B At Pool Live Kind Buf Fit Small Low Tab Br Idx RK Kal Pl V Sz Run.
let q:=eval hnf in split_leaf_bind in lazymatch q with DecCall _ _ _ ?es _=>set(args:=es)end.
change(evaluate(DecCall(strlit "lf")One(strlit "node_new_leaf")args(split_edge(Var Local(strlit "idx"))(strlit "lf")),s)=(None,t))in Run.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ At Run)as(vs & pc & ls & rt & val & u & fin & Args & Look & Enter & Alloc & _ & Site & Store & ->).
unfold args in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite RK,Pl,Kal,V,Sz in Args;injection Args as <-.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some(List.map(fun k=>(strlit k,One))["nib";"nlen";"vptr";"vlen"],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(path_code _ _(proj1 M)_ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(en:=st)in * end.
set(off:=(pl+n2w 1)%w).
assert(Suf:split_buffer s h hp live kinds(rk+off)%w(rl-off)%w)by(apply(split_buffer_suffix _ _ _ _ _ _ _ _ Buf);unfold off;rewrite frame_slot_offset by(pose proof(w2n_lt rl);lia);lia).
assert(Args':has_word en(strlit "nib")(rk+off)%w /\has_word en(strlit "nlen")(rl-off)%w /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,off,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;rewrite ?(proj1 WORD_ADD_0);replace(rl-(pl+n2w 1))%w with((rl-pl)-n2w 1)%w by word_ring;repeat split. }
destruct Args' as(N & L & P & Len).
destruct(returning_leaf_constructor start en u h hp live kinds hdr(rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf Low Tab N L P Len Alloc)as(_ & _ & Tu & _).
destruct(split_allocated_leaf start en u h hp live kinds (rk+off)%w(rl-off)%w ptr size val M B Enter Pool Suf N L P Len Alloc)as(-> & Pu & Bu).
destruct(retained_fresh_root en u h hp live kinds _ leaf_block Pool Pu Bu)as(nh & more & ks & P2 & Fresh & _ & Grow & Keep).
lazymatch type of Store with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Loc:has_word after(strlit "br")br /\has_word after(strlit "lf")hp /\has_word after(strlit "idx")(n2w i))by(unfold after,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Loc as(Br2 & Lf & Id);destruct(Grow br Live)as(B2 & K2);rewrite Kind in K2.
destruct(stored_split_edge after fin h nh more ks hdr br hp i(Var Local(strlit "idx"))(strlit "lf")P2 B2 K2(or_intror Fresh)Tu Low Small Id Br2 Lf Store)as(Pf & Tf & Last & _).
split;[exists nh,more,ks;split;[exact Pf|split;[exact B2|split;[exact K2|split;[exact Grow|intros a l W;exact(Last _ _(Keep _ _ W))]]]]|exact Tf].
Qed.
End Qzb1f.

Module Qzb20.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz61d Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz918 Qz916 Qzcc Qz2c1 Qz3d7 Qz3d4.
Import Qzb1f Qzb1d Qz93c Qza3c Qz936 Qza8f Qza02 Qz8e9.
Theorem retained_new_split_side {F}(start s t:state 64 F)h hp live kinds hdr br rk rl pl ptr size ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start split_new_side s ->split_path_pool s h hp live kinds ->live br ->kinds br=branch_block ->
split_buffer s h hp live kinds rk rl ->w2n pl<=w2n rl ->w2n hdr<=w2n h ->sponge_block_table s hdr ->has_word s(strlit "br")br ->
has_word s(strlit "rk")rk ->has_word s(strlit "rl")rl ->has_word s(strlit "pl")pl ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")size ->
evaluate(split_new_side,s)=(Some(panSem.Return ret),t) ->ret=ValWord br /\retained_path_root s t h hp live kinds br branch_block /\sponge_block_table t hdr.
Proof.
intros M B At Pool In Kind Buf Fit Low Tab Br RK RL Pl P V E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(kal & fin & Read & Sh & SeqAt & Body & ->).
change(eval s(Op asm.Sub[Var Local(strlit "rl");Var Local(strlit "pl")])=Some kal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite RL,Pl in Read;injection Read as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl Body) as(u & Choice & Return) end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _)) as Site.
assert(L:has_word en(strlit "br")br /\has_word en(strlit "vptr")ptr /\has_word en(strlit "vlen")size).
{ unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct L as(BrE & Pe & Ve).
assert(BrU:has_word u(strlit "br")br).
{ unfold has_word;lazymatch type of Choice with evaluate(?p,_)=_=>rewrite(framed_sound(strlit "br")p eq_refl _ _ _ Choice I) end;exact BrE. }
destruct(encoding_return u _ (Var Local(strlit "br")) br ret BrU Return) as(-> & ->);split;[reflexivity|].
assert(Args:has_word en(strlit "rk")rk /\has_word en(strlit "pl")pl /\has_word en(strlit "kal")(rl-pl)%w)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Args as(K & PlE & Kal);pose proof(branch_guard en _ (rl-pl)%w(n2w 0) Kal)as G;destruct(bool_decide((rl-pl)%w=n2w 0))eqn:Side.
- rewrite(take_true _ _ _ _ G)in Choice.
destruct(split_terminal_post en u h hp live kinds br (strlit "vptr")(strlit "vlen")ptr size Pool In Kind BrE Pe Ve Choice)as(nh & more & ks & Pf & Member & Kbr & _ & Grow & Keep).
split;[exists nh,more,ks;auto 7|exact(split_terminal_table en u h hp live kinds br _ _ ptr size hdr Pool In Kind BrE Pe Ve Low Tab Choice)].
- lazymatch type of Choice with evaluate(If ?g ?p ?q,_)=_=>pose proof(reached_child _ _ _ _ _ _ Site(branch_run g p q en _ G))as AtDec end.
rewrite(take_false _ _ _ _ G)in Choice.
assert(Less:w2n pl<w2n rl).
{ assert(Ne:(rl-pl)%w<>n2w 0)by(intro Eq;rewrite Eq in Side;discriminate).
assert(w2n(rl-pl)%w<>0)by(intro Eq;apply Ne;rewrite <-(n2w_w2n(rl-pl)%w),Eq;reflexivity).
rewrite word_sub_w2n in H by(apply WORD_LS;exact Fit);lia. }
destruct(normal_reached_decl _ _ _ _ _ _ _ _ AtDec Choice)as(iw & last & ReadI & AtSeq & Run & ->).
destruct(suffix_nibble_index en h hp live kinds rk rl pl(strlit "rk") Buf Less K PlE)as(i & Small & I);change(eval en(suffix_byte(strlit "rk"))=Some iw)in ReadI;rewrite I in ReadI;injection ReadI as <-.
destruct(seq_done _ _ _ _ Run)as(z & Check & Alloc);pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ Check))as AllocAt.
lazymatch type of Check with evaluate(_,?st)=_=>set(inner:=st)in * end.
pose proof(mpt_fail_guard _ _ inner z(path_code _ _(proj1 M)_ _ AtSeq)Check)as ->.
assert(Ops:has_word inner(strlit "br")br /\has_word inner(strlit "idx")(n2w i) /\has_word inner(strlit "rk")rk /\has_word inner(strlit "kal")(rl-pl)%w /\has_word inner(strlit "pl")pl /\has_word inner(strlit "vptr")ptr /\has_word inner(strlit "vlen")size)by(unfold inner,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8).
destruct Ops as(BrI & Id & Ki & Ka & PlI & Pi & Vi);exact(retained_new_suffix_leaf start inner last h hp live kinds hdr br rk rl pl i ptr size M B AllocAt Pool In Kind Buf Less Small Low Tab BrI Id Ki Ka PlI Pi Vi Alloc).
Qed.
End Qzb20.

Module Qzb21.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz8eb.

Import Qz911.
Import Qz912 Qz913 Qz891 Qzc4.
Import asm.
Import Qz914 Qz61d Qz754 Qz8ae Qzd9 Qz856 Qz854.
Import Qz915 Qz434 Qz1d5.
Import Qz918 Qz916 Qzcc Qz2c1 Qz3d7 Qz3d4.
Import Qz919.
Import Qzaf6 Qzb1e Qzb20 Qzb1d Qza8f Qz8e9 Qz936 Qza02.
Theorem retained_suffix_update_closed {F}(start:state 64 F)h hdr:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->retained_suffix_update start h hdr.
Proof.
intros M B Low s t hp live kinds br child rk rl seg sl pl ptr size ret At Pool Live Kind Valid Old Buf Tab Br Ch Se Sl Rk Rl Pl P V Short Rem E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E) as(sal & fin & Read & Sh & SeqAt & Body & ->).
change(eval s(Op asm.Sub[Var Local(strlit "sl");Var Local(strlit "pl")])=Some sal)in Read;cbn[eval extra.OPT_MMAP]in Read;rewrite Sl,Pl in Read;injection Read as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
lazymatch type of Body with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl Body) as(u & Direct & Rest) end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q _ _ _ eq_refl Rest) as(z & Wrap & Last) end.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_left_run _ _ _)) as DirAt.
pose proof(reached_child _ _ _ _ _ _ SeqAt(seq_right_run _ _ _ _ Direct)) as RestAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_left_run _ _ _)) as WrapAt.
pose proof(reached_child _ _ _ _ _ _ RestAt(seq_right_run _ _ _ _ Wrap)) as LastAt.
assert(L:has_word en(strlit "br")br /\has_word en(strlit "child")child /\has_word en(strlit "seg")seg /\has_word en(strlit "pl")pl /\has_word en(strlit "sal")(sl-pl)%w)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 6).
destruct L as(Be & Ce & Seg & PlE & Sal).
assert(First:split_path_pool u h hp live kinds /\sponge_block_table u hdr /\forall k l,split_buffer s h hp live kinds k l ->split_buffer u h hp live kinds k l).
{ destruct(selected_normal_arm start en u _ _ _ DirAt Direct)as[(_ & Put)|(_ & Skip)].
- destruct(suffix_nibble_index en h hp live kinds seg sl pl(strlit "seg")Old Short Seg PlE)as(i & Small & Id).
destruct(stored_split_edge en u h hp live kinds hdr br child i(suffix_byte(strlit "seg"))(strlit "child")Pool Live Kind Valid Tab Low Small Id Be Ce Put)as(Pu & Tu & Keep & _);auto.
- rewrite evaluate_eqn in Skip;injection Skip as <-;auto. }
destruct First as(Pu & Tu & KeepU).
lazymatch type of Direct with evaluate(?p,_)=_=>set(direct:=p)in * end.
lazymatch type of Wrap with evaluate(?p,_)=_=>set(wrap:=p)in * end.
assert(Ku:forall k w,framed k direct=true ->has_word en k w ->has_word u k w)by(intros k w Fd H;unfold has_word;rewrite(framed_sound k direct Fd _ _ _ Direct I);exact H).
assert(Second:retained_path_root u z h hp live kinds br branch_block /\sponge_block_table z hdr).
{ destruct(selected_normal_arm start u z _ _ _ WrapAt Wrap)as[(Act & Alloc)|(_ & Skip)].
- exact(retained_old_suffix_wrap start u z h hp live kinds hdr br child seg sl pl M B Act Pu Live Kind Valid(KeepU _ _ Old)Short Low Tu(Ku (strlit "br") _ eq_refl Be)(Ku (strlit "child") _ eq_refl Ce)(Ku (strlit "seg") _ eq_refl Seg)(Ku (strlit "sal") _ eq_refl Sal)(Ku (strlit "pl") _ eq_refl PlE)Alloc).
- rewrite evaluate_eqn in Skip;injection Skip as <-;split;[exists hp,live,kinds;auto 8|exact Tu]. }
destruct Second as((nh & more & ks & Pz & Bz & Kz & Grow & KeepZ) & Tz).
assert(K:forall k w,framed k direct=true ->framed k wrap=true ->k<>strlit "sal" ->has_word s k w ->has_word z k w).
{ intros k w Fd Fw Ne H;unfold has_word;rewrite(framed_sound k wrap Fw _ _ _ Wrap I),(framed_sound k direct Fd _ _ _ Direct I);unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(retained_new_split_side start z fin h nh more ks hdr br rk rl pl ptr size ret M B LastAt Pz Bz Kz(KeepZ _ _(KeepU _ _ Buf)) Rem Low Tz(K(strlit "br") _ eq_refl eq_refl ltac:(discriminate) Br)(K(strlit "rk") _ eq_refl eq_refl ltac:(discriminate) Rk)(K(strlit "rl") _ eq_refl eq_refl ltac:(discriminate) Rl)(K(strlit "pl") _ eq_refl eq_refl ltac:(discriminate) Pl)(K(strlit "vptr") _ eq_refl eq_refl ltac:(discriminate) P)(K(strlit "vlen") _ eq_refl eq_refl ltac:(discriminate) V)Last)as(R & (nh2 & final & tags & Pf & Bf & Kf & Grow2 & KeepF) & Tf).
split;[exact R|split;[exists nh2,final,tags;split;[exact Pf|split;[exact Bf|split;[exact Kf|split]]]|exact Tf]].
- intros n H;destruct(Grow n H)as(H1 & X);destruct(Grow2 n H1)as(H2 & Y);split;[exact H2|congruence].
- intros a l H;exact(KeepF _ _(KeepZ _ _(KeepU _ _ H))).
Qed.
End Qzb21.

Module Qzb22.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9 Qz8eb.
Import Qz92b Qz923 Qz925 Qz926 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545 Qza1.
Import Qz942 Qz8ef Qz947 Qz754 Qz948 Qz8ee.
Import Qz949 Qz938 Qz86b Qz112 Qz2f7 Qz8c1 Qz2fc Qz937.
Import Qza75 Qza63 Qza02 Qz94a.
Import Qzad8 Qz434 Qz2fb Qz706.
Import Qzb1c Qzb21 Qzae7 Qzadc Qz910 Qz707 Qza8f.
Theorem stored_extension_dispatch {F}(start s t:state 64 F)h hp live kinds node key len level ptr size hdr:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_choice s ->
split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->node<>n2w 0 ->has_word s(strlit "node")node ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->has_word s(strlit "go")(n2w 0) ->
w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(insert_choice,s)=(None,t) ->
(exists r tag,has_word t(strlit "r")r /\has_word t(strlit "go")(n2w 0) /\retained_path_root s t h hp live kinds r tag /\sponge_block_table t hdr) \/
(let slot:=(node+n2w 48)%w in let child:=theWord(memory t slot)in
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\split_buffer t h hp live kinds key len /\has_word t(strlit "r")node /\has_word t(strlit "go")(n2w 1) /\has_word t(strlit "next_slot")slot /\has_word t(strlit "next_node")child /\live_child live child /\
forall a,indexed_child_slot live kinds a ->memory t a=memory s a).
Proof.
intros M B At Pool In Kind Nz N Buf (Ky & Ln & Le & V & VL) Bound Go Low Table E;
pose proof Pool as(out & dst & sec & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In)) as Tag;rewrite Kind in Tag;change(theWord(memory s node)=n2w 2) in Tag;pose proof(path_code _ _ (proj1 M) _ _ At) as C.
pose proof(branch_guard s _ node (n2w 0) N) as G;destruct(bool_decide(node=n2w 0)) eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
let p:=eval hnf in insert_choice in lazymatch p with If ?g ?yes ?no=>change(evaluate(If g yes no,s)=(None,t)) in E;pose proof(reached_child _ _ _ _ _ _ At(branch_run g yes no s _ G)) as AtK end.
rewrite(take_false _ _ _ _ G) in E;destruct(normal_reached_decl _ _ _ _ _ _ _ _ AtK E) as(val & z & Read & Inner & Run & ->).
assert(Cell:memory s(node+n2w 0)%w=Word(n2w 2)).
{ rewrite(proj1 WORD_ADD_0),<-Tag;destruct(memory s node);reflexivity. }
pose proof(node_field_value s node 0 (n2w 2) val N Cell Read) as ->.
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Run) as(x & Reject & Rest).
assert(K:has_word en(strlit "k")(n2w 2)) by reflexivity.
destruct(reject_hash_normal en x (n2w 2) C K Reject) as(_ & ->).
pose proof(reached_child _ _ _ _ _ _ Inner(seq_right_run _ _ _ _ Reject)) as AtSeq.
destruct(seq_done _ _ _ _ Rest) as(u & W & Choice).
pose proof(reached_child _ _ _ _ _ _ AtSeq(seq_right_run _ _ _ _ W)) as AtIf.
assert(Ne:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
assert(Own:path_returned_root en h node)by(apply pool_returned_root;exists hp,live,kinds;exact(conj Pool(or_intror In))).
pose proof(invalidate_reachable_block_table en u hdr h node C Own Nz Ne Low Table W)as Tu.
destruct(invalidate_split_pool en u h hp live kinds node C Pool In Ne W) as(Post & Loc & KeepBuf).
assert(Nu:has_word u(strlit "node")node) by(unfold has_word;rewrite Loc;exact Ne).
assert(Ku:has_word u(strlit "k")(n2w 2)) by(unfold has_word;rewrite Loc;exact K).
pose proof(branch_guard u _ (n2w 2)(n2w 1) Ku)as T1;pose proof(branch_guard u _ (n2w 2)(n2w 2) Ku)as T2.
rewrite(take_false _ _ _ _ T1),(take_true _ _ _ _ T2)in Choice.
assert(Args:leaf_row_keys u key len level ptr size)by(unfold leaf_row_keys,has_word;rewrite Loc;unfold en;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Off:has_word u(strlit "go")(n2w 0))by(unfold has_word;rewrite Loc;exact Go).
assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ W);exact C).
lazymatch type of AtIf with reached _ _ (If ?g ?yes (If ?f ?m ?n)) _=>pose proof(reached_child _ _ _ _ _ _ AtIf(branch_run g yes (If f m n) u _ T1))as Second;pose proof(reached_child _ _ _ _ _ _ Second(branch_run f m n u _ T2))as Ext end.
destruct(stored_insert_extension start u z h hp live kinds hdr node key len level ptr size M B(retained_suffix_update_closed start h hdr M B Low) Ext Post In Kind(KeepBuf _ _ Buf) Nu Args Off Bound Low Tu Choice)as[(r & tag & R & Done & (nh & more & ks & Pf & Hit & Kr & Grow & Bf) & Tf)|(R & On & Ns & Nc & Valid & Mem & Gl)].
- left;exists r,tag;split;[apply leave_word;[discriminate|exact R]|split;[apply leave_word;[discriminate|exact Done]|split;[exists nh,more,ks;split;[exact Pf|split;[exact Hit|split;[exact Kr|split;[exact Grow|intros a l H;exact(Bf _ _(KeepBuf _ _ H))]]]]|exact Tf]]].
- pose proof(evaluate_invariants _ _ _ _ Choice)as(D & _ & BE & _);destruct(split_read_frame u z h hp live kinds Mem Gl D BE)as(Pz & Bz).
assert(Tz:sponge_block_table z hdr)by(apply(sponge_block_table_frame u z hdr hdr Tu(N.le_refl _));[rewrite Gl;reflexivity|exact D|intros;rewrite Mem;reflexivity]).
right;cbv zeta;change(memory(leave_local s z(strlit "k")))with(memory z);rewrite Mem.
split;[exact(Pz Post)|split;[exact Tz|split;[exact(Bz _ _(KeepBuf _ _ Buf))|split;[apply leave_word;[discriminate|exact R]|split;[apply leave_word;[discriminate|exact On]|split;[apply leave_word;[discriminate|exact Ns]|split;[apply leave_word;[discriminate|exact Nc]|split;[exact Valid|]]]]]]]].
intros a Hit;destruct(invalidate_footprint en u node C Ne W)as(_ & Away).
pose proof Pool as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(live_cache_disjoint (w2n hp)kinds live node a ltac:(pose proof(w2n_lt hp);lia) Blocks In(indexed_slot_structural _ _ _ Hit))as Out;apply Away;unfold cache_cell in Out;tauto.
Qed.
End Qzb22.

Module Qzb23.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8eb.
Import Qz86b.
Import Qz90f Qz90e.
Import Qzad9 Qzada Qz94a Qza02 Qz942 Qz936 Qz8e9 Qz434.
Import Qzae6 Qzadc Qzae7.
Import Qzaf4 Qzb22 Qz926 Qza8f.
Theorem indexed_extension_insert_row {F}(start s t:state 64 F)h hp live kinds hdr root oldslot node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live node ->kinds node=extension_block ->
node<>n2w 0 ->has_word s(strlit "node")node ->has_word s(strlit "slot")oldslot ->has_word s(strlit "result")root ->
insertion_parent live kinds root oldslot ->(oldslot=n2w 0 \/memory s oldslot=Word node) ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(insert_row,s)=(None,t) ->
(exists r,has_word t(strlit "go")(n2w 0) /\has_word t(strlit "result")r /\path_returned_root t h r /\sponge_block_table t hdr) \/
(let next:=(node+n2w 48)%w in let child:=theWord(memory t next)in exists pub,live pub /\has_word t(strlit "result")pub /\
split_path_pool t h hp live kinds /\sponge_block_table t hdr /\split_buffer t h hp live kinds key len /\
has_word t(strlit "go")(n2w 1) /\has_word t(strlit "slot")next /\has_word t(strlit "node")child /\live_child live child).
Proof.
intros M Base At Pool In Kind Nz Node Slot Root Parent Old Buf Keys Bound Low Table E.
do 4 (let val:=fresh "value" in let fin:=fresh "after" in
destruct(normal_reached_decl _ _ _ _ _ _ _ _ At E) as(val & fin & _ & Next & Inner & ->);clear E At;rename Inner into E;rename Next into At).
destruct(seq_done _ _ _ _ E) as(mid & Reset & Rest);destruct(seq_done _ _ _ _ Rest) as(z & Choice & Tail).
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Reset)) as SeqSite.
pose proof(reached_child _ _ _ _ _ _ SeqSite(seq_left_run _ _ _)) as Site.
destruct(assignment_state _ _ _ _ Reset) as(v & [= <-] & ->).
lazymatch type of Choice with evaluate(_,?entry)=_=>set(en:=entry) in * end.
assert(Nd:has_word en(strlit "node")node) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Args:leaf_row_keys en key len level ptr size)by(unfold en,leaf_row_keys,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Keys).
pose proof(stored_extension_dispatch start en z h hp live kinds node key len level ptr size hdr M Base Site Pool In Kind Nz Nd Buf Args Bound eq_refl Low Table Choice)as Act.
assert(Sz:has_word z(strlit "slot")oldslot /\has_word z(strlit "result")root).
{ split;unfold has_word;[rewrite(framed_sound(strlit "slot")insert_choice eq_refl _ _ _ Choice I)|rewrite(framed_sound(strlit "result")insert_choice eq_refl _ _ _ Choice I)];unfold en;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption. }
assert(C:code z=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Choice);exact(path_code _ _(proj1 M)_ _ Site)).
lazymatch type of Tail with evaluate(_,_)=(None,?last)=>set(fin:=last)in * end.
assert(Go:forall w,has_word z(strlit "go")w ->has_word fin(strlit "go")w)by(intros w H;unfold has_word;rewrite(framed_sound(strlit "go")insert_tail eq_refl _ _ _ Tail I);exact H).
destruct Act as[(r & tag & R & Off & (nh & more & ks & Pz & Hit & Kr & Grow & Bz) & Tz)|(Pz & Tz & Bz & R & On & Ns & Nc & Valid & OldCells)].
- destruct(stored_insert_tail z fin h nh more ks hdr root oldslot r C Pz Tz Low(insertion_parent_inherited _ _ _ _ _ _ Grow Parent)Hit(proj1 Sz)(proj2 Sz)R Tail)as(pub & Live & Res & Pf & Tf & _).
left;exists pub;split;[repeat(apply leave_word;[discriminate|]);exact(Go _ Off)|split;[repeat(apply leave_word;[discriminate|]);exact Res|split;[apply pool_returned_root;exists nh,more,ks;exact(conj Pf(or_intror Live))|exact Tf]]].
- destruct(stored_insert_tail z fin h hp live kinds hdr root oldslot node C Pz Tz Low Parent In(proj1 Sz)(proj2 Sz)R Tail)as(pub & Live & Res & Pf & Tf & Bf & Mem & Select).
assert(Same:forall a,memory fin a=memory z a).
{ apply Mem;destruct Parent as[Zero|(_ & Par)];[right;exact Zero|destruct Old as[Zero|Cell];[right;exact Zero|left;rewrite(OldCells oldslot Par);exact Cell]]. }
destruct(Select _ _ Ns Nc)as(Sf & Cf).
right;cbv zeta;exists pub;change(memory _)with(memory fin);rewrite Same.
split;[exact Live|split;[repeat(apply leave_word;[discriminate|]);exact Res|split;[exact Pf|split;[exact Tf|split;[exact(Bf _ _ Bz)|split;[repeat(apply leave_word;[discriminate|]);exact(Go _ On)|split;[repeat(apply leave_word;[discriminate|]);exact Sf|split;[repeat(apply leave_word;[discriminate|]);exact Cf|exact Valid]]]]]]]].
Qed.
End Qzb23.

Module Qzb24.
Import Qza3a.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8eb.
Import Qz86b.
Import Qz90f Qz90e.
Import Qzad9 Qzada Qz94a Qza02 Qz942 Qz936 Qz8e9 Qz434.
Import Qzae6 Qzadc Qzae7.
Import Qzaea Qza8f Qz92e Qz926.
Import Qzaeb Qzaf2 Qza76 Qz940.
Import Qzaf3 Qzae8 Qzb23 Qz945 Qzaaa.
Definition indexed_insert_exit {F}(s:state 64 F)h hdr:=exists r,has_word s(strlit "go")(n2w 0) /\has_word s(strlit "result")r /\path_returned_root s h r /\sponge_block_table s hdr.
Definition framed_indexed_insert_next (track:bool) {F}(s:state 64 F)h hp live kinds hdr key len:=exists root slot child,
live root /\has_word s(strlit "result")root /\indexed_child_slot live kinds slot /\has_word s(strlit "slot")slot /\
live_child live child /\has_word s(strlit "node")child /\memory s slot=Word child /\has_word s(strlit "go")(n2w 1) /\
split_path_pool s h hp live kinds /\(index_table_frame track) s hdr /\split_buffer s h hp live kinds key len.

Definition indexed_insert_next {F} := @framed_indexed_insert_next true F.
Theorem indexed_interior_insert_row {F}(start s t:state 64 F)h hp live kinds hdr root slot node key len level ptr size:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start insert_row s ->split_path_pool s h hp live kinds ->live root ->live_child live node ->
has_word s(strlit "node")node ->has_word s(strlit "slot")slot ->has_word s(strlit "result")root ->indexed_child_slot live kinds slot ->memory s slot=Word node ->
split_buffer s h hp live kinds key len ->leaf_row_keys s key len level ptr size ->w2n level<=w2n len ->w2n hdr<=w2n h ->sponge_block_table s hdr ->evaluate(insert_row,s)=(None,t) ->
indexed_insert_exit t h hdr \/indexed_insert_next t h hp live kinds hdr key len.
Proof.
intros M B Site P Live Child N Sl R Parent Cell Buf Keys Bound Low T E.
destruct(decide(node=n2w 0))as[->|Nz].
- left;exists root;exact(indexed_interior_null_row start s t h hp live kinds hdr root slot key len level ptr size M B Site P Live N Sl R Parent Buf Keys Bound Low T E).
- destruct Child as[Z|In];[contradiction|];pose proof P as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Graph & _);pose proof(proj1(Graph node In))as Tag.
destruct(kinds node)eqn:Kind.
+ exfalso;apply(normal_insert_row_tag s t node(path_code _ _(proj1 M)_ _ Site) N Nz E);exact Tag.
+ left;exists root;exact(indexed_interior_leaf_row start s t h hp live kinds hdr root slot node key len level ptr size M B Site P Live In Kind Nz N Sl R Parent Buf Keys Bound Low T E).
+ destruct(indexed_extension_insert_row start s t h hp live kinds hdr root slot node key len level ptr size M B Site P In Kind Nz N Sl R(or_intror(conj Live Parent))(or_intror Cell)Buf Keys Bound Low T E)as[Done|(pub & V & Res & Pf & Tf & Bf & Go & Slot & Nd & Link)].
* left;exact Done.
* right;set(next:=(node+n2w 48)%w)in *;exists pub,next,(theWord(memory t next));split;[exact V|split;[exact Res|split;[exists node;split;[exact In|left;auto]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
+ destruct(indexed_interior_branch_row start s t h hp live kinds hdr root slot node key len level ptr size M Site P In Kind Nz N Sl R Parent Cell Buf Keys Bound Low T E)as(Pf & Tf & Bf & Res & [Off|(i & Small & Go & Slot & Nd & Link)]).
* left;exists root;split;[exact Off|split;[exact Res|split;[apply pool_returned_root;exists hp,live,kinds;exact(conj Pf(or_intror Live))|exact Tf]]].
* right;set(next:=slot_address node i)in *;exists root,next,(theWord(memory t next));split;[exact Live|split;[exact Res|split;[exists node;split;[exact In|right;split;[exact Kind|exists i;auto]]|split;[exact Slot|split;[exact Link|split;[exact Nd|split;[destruct(memory t next);reflexivity|exact(conj Go(conj Pf(conj Tf Bf)))]]]]]]].
Qed.
End Qzb24.

Module Qzb25.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz304 Qz5cd Qz3d7 Qz99 Qz3d4.
Import Qz8eb.
Import Qz909.

Import Qz90f.
Import Qzadb Qzadc Qz94a Qz936 Qza02 Qzae4 Qzae5 Qz434 Qz926 Qz8e9.
Import Qzae8 Qzae9.
Import Qzb24.
Theorem indexed_interior_loop_closed {F}(start:state 64 F)h hdr lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->indexed_interior_insert_loop start h hdr lower.
Proof.
intros M B Low s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t hp live kinds root slot node key len level ptr size At Go Res Sl N Cell Pool Table Root Node Parent Buf Keys Bound E Time.
assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz15.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(indexed_interior_insert_row start(dec_clock s)u h hp live kinds hdr root slot node key len level ptr size M B Site Pool Root Node N Sl Res Parent Cell Buf Keys Bound Low Table Row)as[(r & Off & R & Pr & Tt)|(pub & next & child & Vpub & Result & Slot & Sl0 & Ch & Nd & Link & On & P & T & KeyB)].
+ assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exists r;auto.
+ assert(Next:reached Qz15.entry_call start(While descent_guard insert_row)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(reached_active_insert_operands start u M B Next On)as(k & l & lev & floor & v & n & K & Lv & L & V & Size & Slice & Fit).
assert(Keep:forall name w,framed name insert_row=true ->has_word s name w ->has_word u name w)by(intros name w Fr H;unfold has_word;rewrite(framed_sound name insert_row Fr _ _ _ Row I);exact H).
destruct Keys as(K0 & L0 & _ & V0 & S0).
assert(KU:=Keep(strlit "key") key eq_refl K0);assert(LU:=Keep(strlit "klen") len eq_refl L0).
unfold has_word in KU,K,LU,L;rewrite K in KU;injection KU as <-;rewrite L in LU;injection LU as <-.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
exact(IH (clock u) ltac:(lia) u eq_refl t hp live kinds pub next child k l lev v n Next On Result Sl0 Nd Link P T Vpub Ch Slot KeyB(conj K(conj L(conj Lv(conj V Size)))) Fit E Time).
Qed.
End Qzb25.

Module Qzb26.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qz45e Qza17.
Import Qz8db Qzc7 Qz2c1 Qz2bf.
Import Qza2a Qz269 Qz8dd Qz5cd.
Import Qza62 Qza7d Qz7ca.
Import Qz932 Qza51 Qza61 Qza5f Qz923 Qz8da.
Import Qza7a Qzad6 Qz8e8 Qz926 Qz925 Qz432.
Definition internal_insertions {F}(start:state 64 F) h hdr lower:=forall s t old,
reached Qz15.entry_call start insert_set_call s ->has_word s(strlit "m")h ->has_word s(strlit "root")old ->
old<>n2w 0 ->memory s h=Word old ->encoded_index_paths s h ->
(theWord(memory s old)=n2w 2 \/theWord(memory s old)=n2w 3) ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->evaluate(insert_set_call,s)=(None,t) ->lower<=clock t ->
path_replacement t h /\sponge_block_table t hdr.
End Qzb26.

Module Qzb27.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz8f0 Qz8e9.
Import Qz923 Qz92c Qz922.
Import Qz91e Qz8aa Qz91b Qz91d Qz91f Qz921 Qz935.
Import Qz936 Qz8f1 Qzd9.
Import Qz93a Qz93b Qz90a Qz88c Qz88d Qz88b Qz88a.
Import Qz93c Qz918 Qz854 Qz4cb.
Import Qz93d Qz61d Qz2c1 Qz890.
Import Qz93e Qz909 Qz908 Qz2c0.
Import Qz940 Qz93f Qz941 Qz2fa Qz2f9 Qz545.
Import Qz942 Qz8ef Qz947 Qz754 Qz948 Qz8ee Qz434.
Import Qz949 Qz938 Qz8c1 Qz2fc Qz937.
Import Qz94a Qz92f Qz304 Qz5cd Qz3d7 Qz99 Qz3d4.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz8e7.
Import Qz8e8 Qz8eb.
Import Qz92b Qz925 Qz92e Qz930.
Import Qz94c Qz931 Qz92a Qz926.
Import Qza78 Qza02.
Import Qzae5 Qzb26.
Theorem internal_insertions_from_loop {F}(start:state 64 F)h hdr lower:
mapped start ->internal_insertion_loop start h hdr lower ->internal_insertions start h hdr lower.
Proof.
intros M Body s t node At H Old Nz Cell Own Tag Floor Table E Time;destruct(assignment_call _ _ _ _ _ E) as(vs & pc & ls & rt & v & z & Args & Look & Run & ->).
assert(Visit:reached Qz15.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply assigned_call_clock;exact E]]]. }
assert(D:FLOOKUP guest_table(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn__mpt_insert_node,One))) by(vm_compute;reflexivity).
destruct(encoded_index_buffer s h Own) as(key & len & Pair & hp & out & dst & root & sec & live & kinds & Layout & Data & Upper).
destruct Layout as(Ptr & Hash & Idx & Room & Low & KLow & Above & (Root & Secure) & Blocks & Graph & Valid & Paths & High).
rewrite Cell in Root;injection Root as <-;destruct Valid as[Bad|In];[contradiction|].
assert(Kind:kinds node=extension_block \/kinds node=branch_block)by(pose proof(proj1(Graph node In))as V;destruct Tag as[Tag|Tag];rewrite Tag in V;destruct(kinds node);try discriminate V;auto).
assert(Pool:split_path_pool s h hp live kinds) by(exists out,dst,sec;repeat first[assumption|split]).
assert(Buf:split_buffer s h hp live kinds key len) by(exact(conj Data Upper)).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs) in Args.
cbn [OPT_MMAP eval] in Args;rewrite Old,Pair in Args.
destruct(FLOOKUP(locals s)(strlit "vptr")) as[p|],(FLOOKUP(locals s)(strlit "vlen")) as[l|];try discriminate Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool eqn:Sh in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en) in * end.
apply Bool.andb_true_iff in Sh as[_ Shapes];apply bool_decide_spec in Shapes;cbn [List.map] in Shapes.
repeat match goal with H:list.LIST_REL _ (_::_) _ |- _=>inversion H;subst;clear H | H:list.LIST_REL _ [] _ |- _=>inversion H;subst;clear H end.
repeat match goal with H:snd _ =shape_of _ |- _=>cbn [snd] in H end.
destruct(shaped_one p ltac:(congruence)) as(ptr & ->);destruct(shaped_one l ltac:(congruence)) as(size & ->).
assert(N:has_word entry(strlit "node")node) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Keys:leaf_row_keys entry key len (n2w 0) ptr size) by(unfold entry,leaf_row_keys,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(internal_insertion_body start entry z h hp live kinds node key len ptr size v hdr lower Body Visit N Pool In Nz Kind Buf Keys Table Run Time)as(r & -> & GraphRoot & Tab).
split;[|exact Tab];eapply(path_result_at_writeback _ h r);[| |exact GraphRoot];unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;[exact H|reflexivity].
Qed.
End Qzb27.

Module Qzb28.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qz45e Qza17.
Import Qz8db Qzc7 Qz2c1 Qz2bf.
Import Qza2a Qz269 Qz8dd Qz5cd.
Import Qza62 Qza7d Qz7ca.
Import Qz932 Qza51 Qza61 Qza5f Qz923 Qz8da.
Import Qza7a Qzad6 Qz8e8 Qz925 Qz432.
Import Qzb26 Qzae9 Qzb27 Qzae5 Qz94a Qz8e9 Qz926 Qz936 Qz2fb Qz2f4 Qzf5.
Definition indexed_extension_root_insertion {F}(start:state 64 F) h hdr lower:=forall s t hp live kinds node key len ptr size,
reached Qz15.entry_call start(While descent_guard insert_row)s ->has_word s(strlit "node")node ->
has_word s(strlit "result")(n2w 0) ->has_word s(strlit "slot")(n2w 0) ->has_word s(strlit "go")(n2w 1) ->
split_path_pool s h hp live kinds ->live node ->node<>n2w 0 ->kinds node=extension_block ->split_buffer s h hp live kinds key len ->
leaf_row_keys s key len(n2w 0)ptr size ->sponge_block_table s hdr ->evaluate(While descent_guard insert_row,s)=(None,t) ->lower<=clock t ->
exists r,has_word t(strlit "result")r /\path_returned_root t h r /\sponge_block_table t hdr.
End Qzb28.

Module Qzb29.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz1d6 Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz89b.
Import Qz8d5 Qz8b2 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8de Qz8e3.
Import Qz8e4 Qz8e5 Qz8b0 Qz8ae Qz8ad Qzb0.
Import Qz258 Qz8b6.
Import Qz86b Qz112.
Import Qz702 Qz2f7 Qz2f8 Qzb2 Qz2f4 Qzf3 Qz1f Qz100 Qzb1 Qza1 Qza2.
Import Qz304 Qz5cd Qz3d7 Qz99 Qz3d4.
Import Qz8eb.
Import Qz909.

Import Qz90f.
Import Qzadb Qzadc Qz94a Qz936 Qza02 Qzae4 Qzae5 Qz434 Qz926 Qz8e9.
Import Qzb25 Qzb23 Qzae9 Qzb28.
Theorem indexed_extension_root_closed {F}(start:state 64 F)h hdr lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->indexed_extension_root_insertion start h hdr lower.
Proof.
intros M B Low s t hp live kinds node key len ptr size At N Res Slot Go Pool In Nz Kind Buf Keys Table E Time.
assert(G:eval s descent_guard=Some(ValWord(n2w 1))) by(cbn [descent_guard run_guard eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite G in E;cbn [bool_decide] in E.
destruct(clock s=?0) eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(insert_row,dec_clock s)) as[[o|]u] eqn:Row.
- pose proof(byte_flow_sound insert_row eq_refl _ _ _ Row) as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached Qz15.entry_call start insert_row(dec_clock s)) by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
destruct(indexed_extension_insert_row start(dec_clock s)u h hp live kinds hdr(n2w 0)(n2w 0)node key len(n2w 0)ptr size M B Site Pool In Kind Nz N Slot Res(or_introl eq_refl)(or_introl eq_refl)Buf Keys (N.le_0_l _) Low Table Row)as[(r & Off & R & Ready & Tab)|(pub & Member & R & P & T & KeyB & On & Sl & Nd & Ch)].
+ assert(Stop:eval u descent_guard=Some(ValWord(n2w 0)))by(cbn[descent_guard run_guard eval];rewrite Off;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as <-;exists r;auto.
+ assert(Next:reached Qz15.entry_call start(While descent_guard insert_row)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
destruct(reached_active_insert_operands start u M B Next On)as(k & l & lev & floor & v & n & K & Lv & L & V & Size & Slice & Fit).
assert(Keep:forall name w,framed name insert_row=true ->has_word s name w ->has_word u name w)by(intros name w Fr H;unfold has_word;rewrite(framed_sound name insert_row Fr _ _ _ Row I);exact H).
destruct Keys as(K0 & L0 & _ & V0 & S0).
assert(KU:=Keep(strlit "key") key eq_refl K0);assert(LU:=Keep(strlit "klen") len eq_refl L0).
unfold has_word in KU,K,LU,L;rewrite K in KU;injection KU as <-;rewrite L in LU;injection LU as <-.
set(slot:=(node+n2w 48)%w)in *;set(child:=theWord(memory u slot))in *.
apply(indexed_interior_loop_closed start h hdr lower M B Low u t hp live kinds pub slot child k l lev v n Next On R Sl Nd);[unfold child;destruct(memory u slot);reflexivity|exact P|exact T|exact Member|exact Ch|exists node;split;[exact In|left;auto]|exact KeyB|exact(conj K(conj L(conj Lv(conj V Size))))|exact Fit|exact E|exact Time].
Qed.
End Qzb29.

Module Qzb2a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qz45e Qza17.
Import Qz8db Qzc7 Qz2c1 Qz2bf.
Import Qza2a Qz269 Qz8dd Qz5cd.
Import Qza62 Qza7d Qz7ca.
Import Qz932 Qza51 Qza61 Qza5f Qz923 Qz8da.
Import Qza7a Qzad6 Qz8e8 Qz926 Qz925 Qz432.
Import Qzb29 Qzb25 Qzae9 Qzb27 Qzb26 Qzae5 Qz94a Qz936.
Theorem internal_updates_closed {F}(start:state 64 F) h hdr lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
timed_internal_updates start h hdr lower.
Proof.
intros M B Low Prior Saved.
assert(Ins:internal_insertions start h hdr lower).
{ apply(internal_insertions_from_loop start h hdr lower M).
intros s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz [Kind|Kind] Buf Args T Loop Bound.
- exact(indexed_extension_root_closed start h hdr lower M B Low s t hp live kinds node key len ptr size Hit N R Slot Go P In Nz Kind Buf Args T Loop Bound).
- exact(indexed_branch_root_loop start s t h hp live kinds hdr node key len(n2w 0)ptr size lower M B Low(indexed_interior_loop_closed start h hdr lower M B Low) Hit Go Slot N P T In Kind Nz Buf Args(N.le_0_l _) Loop Bound). }
intros del s t old;destruct del;cbv zeta;intros Hit H N Nz Cell Graph Tag Alloc Tab E Time.
- exact(saved_delete_setter start s t h old hdr lower M B Prior Saved Hit H N Graph Cell Low Tab E Time).
- apply(Ins s t old Hit H N Nz Cell Graph);tauto.
Qed.
Theorem initialized_index_loop_closed input ctxt s0 k head t hdr h lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->w2n hdr<=w2n h ->
reached Qz15.entry_call start index_loop head ->table_and_tree head hdr h ->
evaluate(index_loop,head)=(None,t) ->lower<=clock t ->table_and_tree t hdr h.
Proof.
intros D start Prior Saved Low Hit Inv E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
exact(timed_index_loop input ctxt s0 k head t hdr h lower D Prior Saved(internal_updates_closed start h hdr lower M(declaration_base _ _ _ D)Low Prior Saved) Low Hit Inv E Time).
Qed.
End Qzb2a.

Module Qzb2b.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qzb0 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz2c0 Qz407 Qzcc Qz9c9.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Import Qzc7 Qz506.
Theorem indexed_builder_restores_heap {F}(s t:state 64 F)mark ret:
code s=guest_table ->heap_ptr_at s mark ->evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->heap_ptr_at t mark.
Proof.
intros C Hp E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & _ & Look & Run & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock s))z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)as(av & body & ps & sh & h & fin & end_ & _ & _ & New & Body & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & final & _ & Phase & ->).
lazymatch type of Phase with evaluate(_,?st)=_=>set(head:=st)in * end.
assert(Mk:has_word head(strlit "mark")mark)by(unfold head,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq index_loop index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(index_loop,head))as[[r|]post]eqn:Loop.
{ injection Phase as -> _;pose proof(byte_flow_sound index_loop eq_refl _ _ _ Loop)as Bad;contradiction. }
assert(Mp:has_word post(strlit "mark")mark)by(unfold has_word;rewrite(framed_sound (strlit "mark") index_loop eq_refl head post None Loop Logic.I);exact Mk).
destruct(returning_sequence (Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "m");Var Local(strlit "out")]) _ post final ret eq_refl Phase)as(after & Root & Rest).
destruct(returning_sequence (Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")]) _ after final ret eq_refl Rest)as(released & Release & End).
assert(Ma:has_word after(strlit "mark")mark)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Root);exact Mp).
assert(Ca:code after=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Root),(evaluate_code_invariant _ _ _ _ Loop);change(code fin=guest_table);rewrite(evaluate_code_invariant _ _ _ _ New);exact C).
destruct(release_mark_effect after released mark Ca Ma Release)as(_ & _ & Gr).
destruct(encoding_return released final (panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
change(heap_ptr_at released mark);unfold heap_ptr_at;rewrite Gr,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma indexed_call_heap_floor {F}(s t:state 64 F)args low:
code s=guest_table ->allocated_through low(globals s) ->evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")args,s)=(None,t) ->allocated_through low(globals t).
Proof.
intros C (mark & Hp & B) E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & _ & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->;exists mark;split;[exact(indexed_builder_restores_heap (set_locals ls(dec_clock s))mid mark rv C Hp Body)|exact B].
Qed.
End Qzb2b.

Module Qzb2c.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qzb0 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz2c0 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Theorem timed_returning_indexed_builder_table input ctxt s0 k s t hdr dst lower ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_build_mpt_indexed)s ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall h,w2n hdr<=w2n h ->forall en,lower<=clock en ->indexed_encoding_fill_at start h hdr en) ->
allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->has_word s(strlit "out")dst ->
w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(function_body guestFn_build_mpt_indexed,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->sponge_block_table t hdr.
Proof.
intros D start At Prior Saved Fill (mark & Hp & Low & Fit) Tab Out Dlow Dfit E Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B;pose proof(path_code _ _(proj1 M)_ _ At)as C.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & rt & val & z & last & Args & Look & Enter & Run & X & Site & Tail & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry Look)as ->.
destruct(encoding_return(set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site Tail)as(av & body & ps & sh & h & fin & end_ & A & L & Ent & New & _ & Init & Body & ->).
cbn in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(function_body guestFn_mpt_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code en)with(code s)in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[|discriminate L];injection L as <- <- <-.
lazymatch type of New with evaluate(_,?st)=_=>set(inside:=st)in * end.
assert(R:has_word inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:has_word inside(strlit "secured")(n2w 0))by reflexivity.
destruct(mpt_new_publishes_root inside fin mark _ _ h C Hp Fit R S New)as((-> & Room & Cap & G & Mem) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st)in * end.
destruct(reached_indexed_empty_layout start u M B Init)as(h & Key & Owned).
assert(H:has_word u(strlit "m")mark)by reflexivity;unfold has_word in Key;rewrite H in Key;injection Key as <-.
assert(Tu:sponge_block_table u hdr).
{ apply(sponge_block_table_frame s u hdr hdr Tab(N.le_refl _));[change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ New))|intros a _ Small;apply Mem;left;lia]. }
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Init Body)as(v & final & Read & _ & To & Phase & ->).
set(head:=set_var(strlit "i")v u)in *.
change(evaluate(Seq index_loop index_root_tail,head)=(Some(panSem.Return ret),final))in Phase.
rewrite(evaluate_eqn(Seq _ _))in Phase;cbn[evaluate_body]in Phase;rewrite fix_clock_evaluate in Phase.
destruct(evaluate(index_loop,head))as[[r|]post]eqn:Loop.
{ injection Phase as -> _;pose proof(byte_flow_sound index_loop eq_refl _ _ _ Loop)as Bad;contradiction. }
rename Phase into Finish.
assert(Inv:table_and_tree head hdr mark).
{ split;[exact(empty_index_path_graph u mark Owned)|split;[exact Tu|unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
assert(Clk:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finish);change(lower<=clock final)in Time;lia).
assert(Head:reached Qz15.entry_call start index_loop head)by(eapply reached_child;[exact To|apply seq_left_run]).
assert(Post:reached Qz15.entry_call start index_root_tail post)by(eapply reached_child;[exact To|apply seq_right_run;exact Loop]).
destruct(initialized_index_loop_closed input ctxt s0 k head post hdr mark lower D Prior Saved Low Head Inv Loop Clk)as(Graph & Tpost & Handle).
assert(O:has_word head(strlit "out")dst)by(unfold head,u,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
assert(Mark:has_word head(strlit "mark")mark)by(unfold head,u,en,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
apply(timed_root_tail_via_fills start post final mark hdr dst mark ret lower M B Low (Fill mark Low) Post Graph Handle);try assumption.
- unfold has_word;rewrite(framed_sound (strlit "out") index_loop eq_refl head post None Loop Logic.I);exact O.
- unfold has_word;rewrite(framed_sound (strlit "mark") index_loop eq_refl head post None Loop Logic.I);exact Mark.
Qed.
End Qzb2c.

Module Qzb2d.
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
Import Qz633 Qz9e1.

Import Qza17 Qz1df.
Import Qza29 Qza1a Qz1d1 Qza2a Qza1f Qz3b0 Qz2ef.
Definition tx_root_binding(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "txr" /\ f=strlit "alloc")|_=>false end.
Definition tx_root_body:=match prefix_target tx_root_binding [] byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition tx_root_allocation:=DecCall(strlit "txr")One(strlit "alloc")[panLang.Const(n2w 32)]tx_root_body.
Definition at_tx_trie(p:prog 64):=match p with Seq(panLang.Call _ f [_;_;Var Local k]) _=>bool_decide(f=strlit "build_mpt_indexed" /\ k=strlit "txr")|_=>false end.
Example tx_root_steps:prefix_target tx_root_binding [] byte_tail=Some tx_root_allocation /\
prefix_target at_tx_trie [strlit "txr"] tx_root_body=Some indexed_transactions /\
forallb(excluded_entry tx_root_binding writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem header_transaction_digest_buffer {F}(s t:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
exists pre last dst,reached payload_header_body s indexed_transactions pre /\
evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\has_word pre(strlit "txr")dst /\
w2n hdr<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros M H Cap Run;destruct tx_root_steps as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _ (reached_root _ _) Run)as(first & lastb & Rb & _ & Byte).
destruct(after_byte_store _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached payload_header_body s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:allocated_through(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(runtime_heap_floor payload_header_body s (w2n hdr) (proj1 M) _ tx_root_binding Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(excluded_reach _ _ C _ _ _ _ (proj1 M) No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(reached_literal_allocation s entry z payload_header_body (strlit "txr") tx_root_body 32 dst ret (path_mapped _ _ _ _ M At) Ptr Fit ltac:(vm_compute;reflexivity) At Body)as(bound & fin & Site & Mb & L & _ & _ & Room & Limit & Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre & last & Next & Slots & End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold has_word;rewrite(Slots _ (or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qzb2d.

Module Qzb2e.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d0 Qz1d1 Qz509 Qz34e Qz248 Qzf Qzd Qz3bc Qz459.
Section Spine.
Variables (mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_spine(p:prog 64):bool:=
if mark p then match p with Seq a b=>excludes_site mark allowed a &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_spine b
|Dec _ _ _ b=>checked_spine b|DecCall _ _ f _ b=>allowed f &&checked_spine b|_=>false end.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Lemma spine_caller_path {F} p:checked_spine p=true ->forall(s t:state 64 F) goal,
code s=guest_table ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(reach_first _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(child_code _ _ _ _ C Edge)as Cu;
cbn[checked_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso;
first[pose proof(excluded_reach mark allowed closed _ _ _ _ Cu L Tail);congruence|pose proof(excluded_reach mark allowed closed _ _ _ _ Cu R Tail);congruence].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
Theorem spine_site_unique {F} p (s u v:state 64 F) goal:checked_spine p=true ->code s=guest_table ->mark goal=true ->
reached p s goal u ->reached p s goal v ->u=v.
Proof.
intros Q C Mark A B;eapply caller_mark_unique;[exact(spine_caller_path p Q s u goal C A Mark)|exact(spine_caller_path p Q s v goal C B Mark)].
Qed.
End Spine.
End Qzb2e.

Module Qzb2f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz1d1 Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz7ce Qz7b0 Qz348 Qz34b Qzb Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1 Qz248.
Open Scope N_scope.

Import Parameters.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz1e2 Qz11 Qza1 Qzc4 Qz1e.
Import Qz1e3 Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz15 Qz1db Qz1a0 Qz9b Qz30f Qz306.
Import SourceSemantics.
Import Qz2ef Qz26 Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz96 Qz459 Qz15 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Local Opaque guestAst guest_table.
Import Qz9d9.
Import lemmas.
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qz45e Qza17.
Import Qzb2d Qzb2e.
Definition header_trie_leaf f:=negb(bool_decide(f=strlit "payload_header" \/ f=strlit "run_attempt" \/ f=strlit "verify_stateless_new_payload" \/ f=strlit "main" \/ f=strlit "attempt_l1" \/ f=strlit "attempt_l2" \/ f=strlit "attempt_l3" \/ f=strlit "attempt_l4" \/ f=strlit "attempt_l5" \/ f=strlit "attempt_l6" \/ f=strlit "attempt_l7")).
Example header_trie_single_site:
forallb(excluded_entry at_tx_trie header_trie_leaf)(functions guestAst)=true /\
checked_spine at_tx_trie header_trie_leaf payload_header_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem transaction_digest_at_reached_call {F}(s t pre:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->reached payload_header_body s indexed_transactions pre ->
exists dst,has_word pre(strlit "txr")dst /\w2n hdr<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros M H Cap Run At.
destruct(header_transaction_digest_buffer s t hdr ret M H Cap Run)as(p & last & dst & Site & _ & Facts).
assert(U:p=pre)by(eapply(spine_site_unique at_tx_trie header_trie_leaf (proj1 header_trie_single_site) payload_header_body s p pre indexed_transactions (proj2 header_trie_single_site) (proj1 M) eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End Qzb2f.

Module Qzb30.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz2c0 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Import Qza4d Qzb2b Qza29 Qzb2c Qzb2f Qza2a Qz7d9 Qza17 Qz9f9 Qz3b0 Qza16.
Import Qz9b Qzb0.
Definition withdrawal_array_bytes:exp 64:=Op asm.Add [Panop Mul [Var Local(strlit "nwd");panLang.Const(n2w 16)];panLang.Const(n2w 16)].
Definition allocate_withdrawal_array:=Call(Some(Some(Global,strlit "wd_rlp_slices"),None))(strlit "alloc")[withdrawal_array_bytes].
Theorem withdrawal_array_allocated {F}(s t:state 64 F)hp n:
code s=guest_table ->heap_ptr_at s hp ->has_word s(strlit "nwd")n ->evaluate(allocate_withdrawal_array,s)=(None,t) ->
let bytes:=((n*n2w 16)+n2w 16)%w in let next:=heap_next hp bytes in
globals t=(globals s |+ (strlit "heap_ptr",ValWord next)) |+ (strlit "wd_rlp_slices",ValWord hp) /\
locals t=locals s /\memory t=memory s /\w2n next<=w2n heap_limit /\(w2n hp<=w2n heap_limit ->w2n hp+w2n bytes<=w2n next).
Proof.
intros C Hp N E;cbn zeta.
assert(A:eval s withdrawal_array_bytes=Some(ValWord((n*n2w 16)+n2w 16)%w)).
{ unfold withdrawal_array_bytes;cbn[eval extra.OPT_MMAP];rewrite N;reflexivity. }
unfold allocate_withdrawal_array in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite A in E;cbn[option.OPTION_BIND]in E.
destruct(lookup_code _ _ _)as[[pc [ls sh]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|] z]eqn:B;[destruct r|];try discriminate E.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Bytes:has_word entry(strlit "n")((n*n2w 16)+n2w 16)%w)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return entry z _ _ C Bytes B)as(base & At & Room & Lim & -> & Mem & G).
change(heap_ptr_at s base)in At;unfold heap_ptr_at in Hp,At;rewrite Hp in At;injection At as <-.
split;[change((globals z |+ (strlit "wd_rlp_slices",ValWord hp))=(globals s |+ (strlit "heap_ptr",ValWord(heap_next hp((n*n2w 16)+n2w 16)%w))) |+ (strlit "wd_rlp_slices",ValWord hp));rewrite G;reflexivity|split;[reflexivity|split;[exact Mem|auto]]].
Qed.
End Qzb30.

Module Qzb31.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Import Qza4d Qzb2b Qza29 Qzb2c Qzb2f Qza2a Qz7d9 Qza17 Qz9f9 Qz3b0 Qza16.
Import Qz9b Qzb0.
Import Qz2c0 Qzb30.
Definition withdrawal_loop_phase:=match after_header_trie with Dec _ _ _ (Seq _ (Dec _ _ _ q))=>q|_=>panLang.Skip end.
Definition withdrawals_loop:=match withdrawal_loop_phase with Seq p _=>p|_=>panLang.Skip end.
Definition withdrawal_builder_tail:=match withdrawal_loop_phase with Seq _ q=>q|_=>panLang.Skip end.
Theorem reached_withdrawal_array_frame {F}(s t:state 64 F)hdr dst ret:
mapped s ->allocated_through(w2n hdr)(globals s) ->has_word s(strlit "wr")dst ->
evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->
exists n base next head last,reached after_header_trie s withdrawal_loop_phase head /\evaluate(withdrawal_loop_phase,head)=(Some(panSem.Return ret),last) /\
eval s(header_load(strlit "pl")56)=Some(ValWord n) /\has_word head(strlit "i")(n2w 0) /\has_word head(strlit "nwd")n /\has_word head(strlit "wr")dst /\
FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\heap_ptr_at head next /\
w2n hdr<=w2n base /\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next /\w2n next<=w2n heap_limit /\
memory head=memory s /\(sponge_block_table s hdr ->sponge_block_table head hdr).
Proof.
intros M (base & Hp & Low & Cap) Dest E.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(v & z & Read & _ & Site & Body & ->).
destruct(scalar_load_word _ _ _ Read)as(n & ->).
set(en:=set_var(strlit "nwd")(ValWord n)s)in *.
destruct(returning_sequence allocate_withdrawal_array _ en z ret eq_refl Body)as(u & Alloc & Tail).
assert(N:has_word en(strlit "nwd")n)by reflexivity.
destruct(withdrawal_array_allocated en u base n (proj1 M) Hp N Alloc)as(Gu & Lu & Mem & Limit & Room).
set(next:=heap_next base((n*n2w 16)+n2w 16)%w)in *.
lazymatch type of Tail with evaluate(?p,_)=_=>assert(At:reached after_header_trie s p u)by(eapply reached_child;[exact Site|apply seq_right_run;exact Alloc])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At Tail)as(i & last & [= <-] & _ & Hit & Run & ->).
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in *.
exists n,base,next,head,last;refine (conj Hit (conj Run (conj Read (conj eq_refl (conj _ (conj _ (conj _ (conj _ (conj Low (conj (Room Cap) (conj Limit _))))))))))).
- unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact N.
- unfold head,en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Dest.
- change(FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- change(heap_ptr_at u next);unfold heap_ptr_at;rewrite Gu,!FLOOKUP_UPDATE;reflexivity.
- split;[exact Mem|].
intro T;apply(sponge_block_table_frame s head hdr hdr T(N.le_refl _));[change(FLOOKUP(globals u)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"));rewrite Gu,!FLOOKUP_UPDATE;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Alloc))|intros a _ _;change(memory u a=memory s a);rewrite Mem;reflexivity].
Qed.

Theorem reached_withdrawal_array {F}(s t:state 64 F)hdr dst ret:
mapped s ->allocated_through(w2n hdr)(globals s) ->has_word s(strlit "wr")dst ->
evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->
exists n base next head last,reached after_header_trie s withdrawal_loop_phase head /\evaluate(withdrawal_loop_phase,head)=(Some(panSem.Return ret),last) /\
eval s(header_load(strlit "pl")56)=Some(ValWord n) /\has_word head(strlit "i")(n2w 0) /\has_word head(strlit "nwd")n /\has_word head(strlit "wr")dst /\
FLOOKUP(globals head)(strlit "wd_rlp_slices")=Some(ValWord base) /\heap_ptr_at head next /\
w2n hdr<=w2n base /\w2n base+w2n((n*n2w 16)+n2w 16)%w<=w2n next /\w2n next<=w2n heap_limit /\
(sponge_block_table s hdr ->sponge_block_table head hdr).
Proof.
intros M Floor D E;destruct(reached_withdrawal_array_frame s t hdr dst ret M Floor D E)
as(n & base & next & head & last & Hit & Run & Read & I0 & Count & W & Slots & Hp & Lo & Size & Cap & _ & Tab).
exists n,base,next,head,last;repeat first[assumption|split].
Qed.
End Qzb31.

Module Qzb32.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qzb0 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz2c0 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Import Qza4d Qzb2b Qza29 Qzb2c Qzb2f Qza2a Qz7d9 Qza17 Qz9f9 Qz3b0 Qza16.
Lemma empty_indexed_call_table {F}(s t:state 64 F)array count out dst hdr:
mapped s ->allocated_through(w2n hdr)(globals s) ->sponge_block_table s hdr ->
eval s count=Some(ValWord(n2w 0)) ->eval s out=Some(ValWord dst) ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
evaluate(Call(Some(None,None))(strlit "build_mpt_indexed")[array;count;out],s)=(None,t) ->sponge_block_table t hdr.
Proof.
intros M (mark & Hp & Low & Fit) Tab N O Dlow Dfit E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite N,O in Args;destruct(eval s array);[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Nz:has_word en(strlit "n")(n2w 0))by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(D:has_word en(strlit "out")dst)by reflexivity.
destruct(empty_index_builder_frame en mid mark dst rv M Hp Fit Nz D Dfit Body)as(_ & Globals & Older).
apply(sponge_block_table_frame en mid hdr hdr Tab(N.le_refl _));[apply Globals;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros;apply Older;lia].
Qed.
End Qzb32.

Module Qzb33.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Import Qza4d Qzb2b Qza29 Qzb2c Qzb2f Qza2a Qz7d9 Qza17 Qz9f9 Qz3b0 Qza16.
Import Qz9b Qzb0.
Import Qz2c0 Qzb30.
Import Qzb31 Qzb32.
Definition withdrawal_row:=match withdrawals_loop with While _ row=>row|_=>panLang.Skip end.
Definition after_withdrawal_trie:=match withdrawal_builder_tail with Seq _ p=>p|_=>panLang.Skip end.
End Qzb33.

Module Qzb34.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb33 Qz9d Qz9c Qz22.
Definition publish_withdrawal := match withdrawal_row with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem publish_withdrawal_descriptor {F}(s t:state 64 F) base i buf size:
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->
has_word s(strlit "i")i -> FLOOKUP(locals s)(strlit "e")=Some(panSem.RStruct[ValWord buf;ValWord size]) ->
evaluate(publish_withdrawal,s)=(None,t) ->
let slot:=(base+i*n2w 16)%w in
locals t=locals s |+ (strlit "i",ValWord(i+n2w 1)%w) /\ globals t=globals s /\
memory t slot=Word buf /\ memory t(slot+n2w 8)%w=Word size /\
forall a,a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Base I Pair Run;cbn zeta.
destruct(seq_done _ _ _ _ Run) as(u & A & Rest).
destruct(seq_done _ _ _ _ Rest) as(v & B & Adv).
destruct(store_keeps_bindings _ _ _ _ A) as(Lu & Gu).
destruct(store_keeps_bindings _ _ _ _ B) as(Lv & Gv).
set(slot:=(base+i*n2w 16)%w).
lazymatch type of A with evaluate(Store ?de ?val,s)=_ =>
assert(D:eval s de=Some(ValWord slot)) by(cbn[eval OPT_MMAP];rewrite Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 0))%w)=Some(ValWord slot));rewrite(proj1 WORD_ADD_0);reflexivity);
assert(V:eval s val=Some(ValWord buf)) by(cbn[eval];rewrite Pair;reflexivity) end.
destruct(stored_word _ _ _ _ _ _ D V A) as(_ & Wa & Fa).
lazymatch type of B with evaluate(Store ?de ?val,u)=_ =>
assert(D':eval u de=Some(ValWord(slot+n2w 8)%w)) by(cbn[eval OPT_MMAP];rewrite Lu,Gu,Base,I;change(Some(ValWord(base+(i*n2w 16+n2w 8))%w)=Some(ValWord(slot+n2w 8)%w));unfold slot;rewrite WORD_ADD_ASSOC;reflexivity);
assert(V':eval u val=Some(ValWord size)) by(cbn[eval];rewrite Lu,Pair;reflexivity) end.
destruct(stored_word _ _ _ _ _ _ D' V' B) as(_ & Wb & Fb).
assert(Ne:slot<>(slot+n2w 8)%w).
{ intro Eq;apply(f_equal(fun x=>(x-slot)%w)) in Eq;rewrite WORD_SUB_REFL,WORD_ADD_SUB2 in Eq;discriminate. }
destruct(assignment_state _ _ _ _ Adv) as(val & Inc & ->).
cbn [eval OPT_MMAP] in Inc;rewrite Lv,Lu,I in Inc;injection Inc as <-.
split;[cbn [set_var set_locals locals];rewrite Lv,Lu;reflexivity|split;[exact(eq_trans Gv Gu)|]].
split;[exact(eq_trans(Fb _ Ne)Wa)|split;[exact Wb|intros a X Y;exact(eq_trans(Fb a Y)(Fa a X))]].
Qed.
End Qzb34.

Module Qzb35.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz417 Qz3f2 Qz3df Qz2e9 Qz3fc Qz163.
Theorem measure_list_continuation {F} (s t:state 64 F) payload tail ret:
mapped s ->has_word s(strlit "payload")payload ->evaluate(DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"]tail,s)=(Some(panSem.Return ret),t) ->
exists entry fin:state 64 F,evaluate(tail,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\ globals t=globals fin /\
locals entry=locals s |+ (strlit "hl",ValWord(n2w(header_width payload))) /\mapped entry /\
globals entry=globals s /\memory entry=memory s /\be entry=be s.
Proof.
intros Map Pay E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & rv & z & fin & A & L & Measure & Run & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite Pay in A;injection A as <-;rewrite(proj1 Map) in L.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One))) by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn L) as (w & [= <-] & Arg & ->).
assert(Pure:@preserves_data F(function_body guestFn_rlp_list_header_len)).
{ apply(arithmetic_body_sound (arithmetic_function 4) (arithmetic_functions_sound 4));vm_compute;reflexivity. }
pose proof(Pure (set_locals ls(dec_clock s)) z _ (proj1 Map) Measure) as Data.
pose proof(f_equal fst Data) as Mem;pose proof(f_equal snd Data) as Gl.
change(memory z=memory s) in Mem;change(globals z=globals s) in Gl.
pose proof(exact_list_length (set_locals ls(dec_clock s)) z payload rv (proj1 Map) Arg Measure) as ->.
pose proof(mapped_preserved _ _ _ _ Measure Map) as Mz;pose proof(evaluate_invariants _ _ _ _ Measure) as (D & _ & BE & _).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
exists entry,fin;split;[exact Run|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Mz|]]]]];auto.
Qed.
End Qzb35.

Module Qzb36.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz422 Qz11 Qz7ba Qz1b8 Qzfe Qzc7 Qz2c0 Qz19d Qz3d4.
Definition finish_list_tail :=
match function_body guestFn_rlp_finish_list with Dec _ _ _ (DecCall _ _ _ _ q)=>q|_=>Skip end.
Definition finish_copy_dst:exp 64:=Op asm.Add[loc "dst";loc "hl"].
Definition finish_copy_source:exp 64:=Op asm.Add[loc "dst";Const(n2w 9)].
Theorem finish_list_tail_range {F}(s t:state 64 F) dst n ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "hl")(n2w 1) ->
has_word s(strlit "payload")(n2w n) ->n<=48 ->w2n dst+64<dimword 64 ->
evaluate(finish_list_tail,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+n)) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)64.
Proof.
intros M D H P B Fit E.
set(copy:=discard "memcpy"[finish_copy_dst;finish_copy_source;loc "payload"]).
set(header:=discard "rlp_encode_list_header"[loc "dst";loc "payload"]).
change(evaluate(Seq copy(Seq header(panLang.Return(Op asm.Add[loc "hl";loc "payload"]))),s)=(Some(panSem.Return ret),t)) in E.
destruct(returning_sequence copy _ _ _ _ eq_refl E) as(u & Copy & R).
destruct(returning_sequence header _ _ _ _ eq_refl R) as(v & Header & End).
assert(A:eval s finish_copy_dst=Some(ValWord(dst+n2w 1)%w)) by
(unfold finish_copy_dst;cbn [eval OPT_MMAP loc];rewrite D,H;reflexivity).
assert(Pos:w2n(dst+n2w 1)%w=w2n dst+1) by (apply frame_slot_offset;lia).
destruct(Qz19d.copy_call_range s u finish_copy_dst finish_copy_source (loc "payload") _ n (proj1 M) A P
ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Copy) as(Lu & W).
assert(Gu:globals u=globals s) by(exact(globals_check_sound _ copy_globals_env copy eq_refl s u _ (proj1 M) Copy)).
pose proof(mapped_preserved _ _ _ _ Copy M) as Mu.
destruct(ordinary_call_exit _ _ _ _ _ Header Logic.I) as(vs & pc & ls & rt & val & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval u)[loc "dst";loc "payload"]=Some vs) in Args.
cbn [OPT_MMAP eval loc] in Args;rewrite Lu,D,P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_ =>
destruct(returning_list_header entry z dst val (proj1 Mu) eq_refl ltac:(lia) Call) as(k & K & _ & Gz & Z) end.
assert(Rv:eval(set_locals(locals u)z)(Op asm.Add[loc "hl";loc "payload"])=Some(ValWord(n2w(1+n)))).
{ cbn [eval OPT_MMAP loc set_locals locals];rewrite Lu,H,P;change(Some(@ValWord 64 (n2w 1+(n2w n+n2w 0))%w)=Some(ValWord(n2w(1+n))));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
destruct(encoding_return _ _ _ _ _ Rv End) as(-> & ->).
split;[reflexivity|split;[exact(eq_trans Gz Gu)|intros a Outside;change(memory z a=memory s a);rewrite Z by (cbn [set_locals dec_clock] in *;lia);apply W;lia]].
Qed.
End Qzb36.

Module Qzb37.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb35 Qzb36 Qz99 Qz3fc.
Theorem finish_short_list_range {F}(s t:state 64 F) dst n ret:
mapped s ->has_word s(strlit "dst")dst ->has_word s(strlit "payload_end")(dst+n2w(9+n))%w ->
n<=48 ->w2n dst+64<dimword 64 ->evaluate(function_body guestFn_rlp_finish_list,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w(1+n)) /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)64.
Proof.
intros M D P Bound Fit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as(v & z & V & E & ->).
cbn [eval OPT_MMAP] in V;rewrite P,D in V.
change(Some(ValWord((dst+n2w(9+n))-(dst+n2w 9))%w)=Some v) in V.
rewrite <-word_add_n2w,WORD_ADD_ASSOC,WORD_ADD_SUB2 in V;injection V as <-.
set(st:=set_var(strlit "payload")(ValWord(n2w n))s) in E.
assert(Pay:has_word st(strlit "payload")(n2w n)) by(unfold st,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(measure_list_continuation st z (n2w n) finish_list_tail ret M Pay E)
as(entry & fin & Tail & Mem & Gl & L & Me & Ge & We & _).
assert(W:header_width(n2w n)=1).
{ unfold header_width;cbn [asm.word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 55:word 64)) with 55;rewrite w2n_n2w,N.mod_small by (change(dimword 64) with 18446744073709551616;lia).
destruct(55 <? n) eqn:C;[apply N.ltb_lt in C;lia|reflexivity]. }
rewrite W in L.
assert(Ds:has_word entry(strlit "dst")dst) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;unfold st;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(H:has_word entry(strlit "hl")(n2w 1)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Pn:has_word entry(strlit "payload")(n2w n)) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Pay).
destruct(finish_list_tail_range entry fin dst n ret Me Ds H Pn Bound Fit Tail) as(R & G & Out).
split;[exact R|split;[exact(eq_trans Gl(eq_trans G Ge))|intros a Outside;change(memory z a=memory s a);rewrite Mem,Out by exact Outside;exact(f_equal(fun m=>m a)We)]].
Qed.
End Qzb37.

Module Qzb38.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition withdrawal_index_bind :=
match function_body guestFn_encode_withdrawal_rlp with
| DecCall _ _ _ _ (Dec _ _ _ rest) => rest | _ => Skip end.
Definition withdrawal_index_value :=
match withdrawal_index_bind with
| DecCall _ _ _ [_;v] _ => v | _ => Const(n2w 0) end.

Theorem withdrawal_payload_range {F} (s t:state 64 F) buf ret:
mapped s -> has_word s(strlit "buf")buf ->
has_word s(strlit "p")(buf+n2w 9)%w -> w2n buf+180<dimword 64 ->
evaluate(withdrawal_index_bind,s)=(Some(panSem.Return ret),t) ->
exists u fin n, evaluate(withdrawal_finish,u)=(Some(panSem.Return ret),fin) /\
mapped u /\ has_word u(strlit "buf")buf /\ 24<=n<=48 /\
has_word u(strlit "p")(buf+n2w(9+n))%w /\ globals u=globals s /\
unchanged_around_bytes s u (w2n buf+9) n /\ memory t=memory fin /\globals t=globals fin.
Proof.
intros M Buf P Fit E;set(p:=(buf+n2w 9)%w) in *.
assert(Pos:w2n p=w2n buf+9) by (unfold p;apply frame_slot_offset;lia).
change(evaluate(DecCall(strlit "w") One(strlit "rlp_encode_word")[loc "p";withdrawal_index_value]
(Seq cursor_advance withdrawal_after_index),s)=(Some(panSem.Return ret),t)) in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Tail & ->).
cbn [OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s withdrawal_index_value) as [v|] eqn:V in Args;[injection Args as <-|discriminate Args].
destruct(word_arg_value withdrawal_index_value s v eq_refl V) as(w & ->).
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_ =>
destruct(rlp_word_output_range entry z p w val (proj1 M) eq_refl eq_refl ltac:(lia) Call) as(k & K & -> & G & Mem) end.
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Tail) as(next & Adv & Rest).
destruct(advance_by_width _ _ _ _ _ P Adv) as(Pn & Gn & Mn).
assert(Mnxt:mapped next) by (eapply mapped_preserved;[exact Adv|exact(mapped_preserved _ _ _ _ Call M)]).
assert(Bn:has_word next(strlit "buf")buf).
{ destruct(assignment_state _ _ _ _ Adv) as(v & A & ->).
unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf. }
assert(Pos':w2n(p+n2w k)%w=w2n p+k) by(apply frame_slot_offset;lia).
destruct(withdrawal_reaches_finish next fin _ ret Mnxt Pn ltac:(lia) Rest)
as(u & j & Finish & Mu & Bu & J & Pu & Gu & Wu).
exists u,fin,(k+j);split;[exact Finish|split;[exact Mu|split;[unfold has_word in *;rewrite Bu;exact Bn|split;[lia|split]]]].
- unfold p in Pu;rewrite <- !word_add_n2w,!WORD_ADD_ASSOC;exact Pu.
- split;[change(globals z=globals s) in G;congruence|split;[|split;reflexivity]].
intros a H;rewrite Wu by lia;rewrite Mn;apply Mem;lia.
Qed.
End Qzb38.

Module Qzb39.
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
Import Qzf Qz1e Qzb0 Qz9b Qz1a0.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma exact_allocate_binding {F}(s t:state 64 F) key e tail n hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->
evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),mapped b /\locals b=locals s |+(key,ValWord hp) /\memory b=memory s /\
heap_ptr_at b(heap_next hp(n2w n)) /\w2n hp+n<=w2n(heap_next hp(n2w n)) /\w2n(heap_next hp(n2w n))<=w2n heap_limit /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\globals t=globals fin /\globals b=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w n))).
Proof.
intros M H Fit Small V E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
cbn [extra.OPT_MMAP] in Args;rewrite V in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(heap_alloc_return en z (n2w n) val (proj1 M) eq_refl Call) as(p & Hp & Room & Limit & -> & Mem & Gl) end.
change(heap_ptr_at s p) in Hp;unfold heap_ptr_at in H,Hp;rewrite H in Hp;injection Hp as <-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(mapped_preserved _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body (conj eq_refl (conj eq_refl Gl))))).
Qed.
End Qzb39.

Module Qzb3a.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb38 Qza2c Qzb39 Qz99 Qz9b Qz2e9 Qz1a0.
Definition withdrawal_buffer_body :=
match function_body guestFn_encode_withdrawal_rlp with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem allocated_withdrawal_payload {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->
exists u fin n,evaluate(withdrawal_finish,u)=(Some(panSem.Return ret),fin) /\
mapped u /\ has_word u(strlit "buf")hp /\ 24<=n<=48 /\ has_word u(strlit "p")(hp+n2w(9+n))%w /\
heap_ptr_at u(heap_next hp(n2w 64)) /\ w2n hp+64<=w2n(heap_next hp(n2w 64)) /\
w2n(heap_next hp(n2w 64))<=w2n heap_limit /\ unchanged_around_bytes s u (w2n hp+9)n /\ memory t=memory fin /\globals t=globals fin /\globals u=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 64))).
Proof.
intros M Hp Bound E.
destruct(exact_allocate_binding s t (strlit "buf") (Const(n2w 64)) withdrawal_buffer_body 64 hp ret M Hp Bound
ltac:(vm_compute;reflexivity) eq_refl E) as (b & out & Mb & Lb & Mem & Hb & Room & Limit & Body & Mt & Gt & Gb).
assert(Buf:has_word b(strlit "buf")hp) by(unfold has_word;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(Dec(strlit "p")One(Op asm.Add[loc "buf";Const(n2w 9)])withdrawal_index_bind,b)=(Some(panSem.Return ret),out)) in Body.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (v & z & V & Run & ->).
cbn [eval OPT_MMAP] in V;rewrite Buf in V;injection V as <-.
set(entry:=set_var _ _ b) in Run.
assert(Be:has_word entry(strlit "buf")hp) by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(Pe:has_word entry(strlit "p")(hp+n2w 9)%w) by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(withdrawal_payload_range entry z hp ret Mb Be Pe ltac:(change(w2n heap_limit) with 2952790016 in Bound;change(dimword 64) with 18446744073709551616;lia) Run)
as(u & fin & n & End & Mu & Bu & Nn & Pu & Gu & Frame & Last & Scope).
exists u,fin,n;split;[exact End|split;[exact Mu|split;[exact Bu|split;[exact Nn|split;[exact Pu|split]]]]].
- unfold heap_ptr_at;rewrite Gu;exact Hb.
- split;[exact Room|split;[exact Limit|split;[intros a H;rewrite Frame by exact H;exact(f_equal(fun m=>m a)Mem)|split;[exact(eq_trans Mt Last)|split;[exact(eq_trans Gt Scope)|exact(eq_trans Gu Gb)]]]]].
Qed.
End Qzb3a.

Module Qzb3b.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb37 Qzb3a Qza2c Qz9b Qz1a0.
Theorem returning_withdrawal_encoding {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_encode_withdrawal_rlp,s)=(Some(panSem.Return ret),t) ->
exists size,25<=size<=49 /\ret=panSem.RStruct[ValWord hp;ValWord(n2w size)] /\
w2n hp+64<=w2n(heap_next hp(n2w 64)) /\w2n(heap_next hp(n2w 64))<=w2n heap_limit /\
globals t=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 64))) /\ unchanged_around_bytes s t (w2n hp)64.
Proof.
intros M Hp Fit Run.
destruct(allocated_withdrawal_payload s t hp ret M Hp Fit Run)
as(u & fin & n & End & Mu & Buf & Nn & P & Hu & Room & Limit & Frame & Mem & Gt & Gu).
destruct(returned_bind_state _ _ _ _ _ _ _ _ End)
as(vs & pc & ls & sh & value & z & last & Args & Look & Compact & Ret & ->).
change(OPT_MMAP(eval u)[loc "buf";loc "p"]=Some vs) in Args.
cbn [OPT_MMAP eval loc] in Args;rewrite Buf,P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "rlp_finish_list")=Some([(strlit "dst",One);(strlit "payload_end",One)],(function_body guestFn_rlp_finish_list,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Compact with evaluate(_,?entry)=_ =>
destruct(finish_short_list_range entry z hp n value Mu eq_refl eq_refl ltac:(lia)
ltac:(change(w2n heap_limit) with 2952790016 in Fit;change(dimword 64) with 18446744073709551616;lia) Compact) as(-> & G & Out) end.
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval OPT_MMAP set_var set_locals locals] in Ret;
rewrite !FLOOKUP_UPDATE in Ret;cbn in Ret;rewrite Buf in Ret;injection Ret as <- <-.
exists(1+n);split;[lia|split;[reflexivity|split;[exact Room|split;[exact Limit|split;[exact(eq_trans Gt(eq_trans G Gu))|]]]]].
intros a Outside;rewrite Mem;change(memory z a=memory s a);rewrite Out by exact Outside;apply Frame;lia.
Qed.
End Qzb3b.

Module Qzb3c.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb33 Qzb34 Qzb3b Qz1a0 Qz9b Qz1e2 Qz8a Qz8e.
Theorem withdrawal_row_effect {F}(s t:state 64 F) hp base i:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->has_word s(strlit "i")i ->
evaluate(withdrawal_row,s)=(None,t) ->
let slot:=(base+i*n2w 16)%w in let next:=heap_next hp(n2w 64) in
exists size,25<=size<=49 /\globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\
w2n hp+64<=w2n next /\w2n next<=w2n heap_limit /\has_word t(strlit "i")(i+n2w 1)%w /\
memory t slot=Word hp /\memory t(slot+n2w 8)%w=Word(n2w size) /\
forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->memory t a=memory s a.
Proof.
intros M H Cap Arr I E;cbn zeta.
destruct(normal_bind _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & u & Args & Look & Call & Body & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_withdrawal_rlp")=Some([(strlit "wd",One)],(function_body guestFn_encode_withdrawal_rlp,Comb[One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look) as ->.
lazymatch type of Call with evaluate(_,?en)=_ =>
destruct(returning_withdrawal_encoding en z hp val M H Cap Call) as(size & B & -> & Room & Limit & G & W) end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st) in Body end.
assert(Gr:FLOOKUP(globals entry)(strlit "wd_rlp_slices")=Some(ValWord base)) by(change(FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base));rewrite G,FLOOKUP_UPDATE;exact Arr).
assert(Ir:has_word entry(strlit "i")i) by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
destruct(publish_withdrawal_descriptor entry u base i hp (n2w size) Gr Ir eq_refl Body) as(Lu & Gu & Wa & Wb & Keep).
exists size;split;[exact B|split;[exact(eq_trans Gu G)|split;[exact Room|split;[exact Limit|split]]]].
- apply leave_word;[discriminate|unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity].
- split;[exact Wa|split;[exact Wb|intros a Low X Y;exact(eq_trans(Keep a X Y)(W a(or_introl Low)))]].
Qed.
End Qzb3c.

Module Qzb3d.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb33 Qzb34 Qzb3b Qz1a0 Qz9b Qz1e2 Qz8a Qz8e.

Import Qzb3c.
Definition withdrawal_slot(base:word 64)(i:N):=(base+n2w(i*16))%w.
Definition withdrawal_prefix {F}(s:state 64 F)(base:word 64)(n filled top:N):=
forall k,k<filled ->exists buf size,
w2n base+n*16<=w2n buf /\ w2n buf+64<=top /\ 25<=size<=49 /\
memory s(withdrawal_slot base k)=Word buf /\memory s(withdrawal_slot base k+n2w 8)%w=Word(n2w size).

Lemma withdrawal_slot_position(base:word 64) n k:
k<n ->w2n base+n*16<dimword 64 ->
w2n(withdrawal_slot base k)=w2n base+k*16 /\w2n(withdrawal_slot base k+n2w 8)%w=w2n base+k*16+8.
Proof.
intros K Fit;assert(P:w2n(withdrawal_slot base k)=w2n base+k*16) by(apply frame_slot_offset;lia).
split;[exact P|rewrite frame_slot_offset by lia;lia].
Qed.

Theorem withdrawal_prefix_step {F}(s t:state 64 F) hp base j n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n base+n*16<=w2n hp ->
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->has_word s(strlit "i")(n2w j) ->j<n ->
withdrawal_prefix s base n j (w2n hp) ->evaluate(withdrawal_row,s)=(None,t) ->
let next:=heap_next hp(n2w 64) in
withdrawal_prefix t base n (j+1)(w2n next) /\globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\
w2n hp+64<=w2n next /\w2n next<=w2n heap_limit /\has_word t(strlit "i")(n2w(j+1)) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M H Cap Room Ar I Lt Prior Run;cbn zeta.
destruct(withdrawal_row_effect s t hp base (n2w j) M H Cap Ar I Run)
as(size & B & G & Grow & Limit & It & Wa & Wb & Keep).
rewrite word_add_n2w in It;rewrite word_mul_n2w in Wa,Wb,Keep.
fold(withdrawal_slot base j) in Wa,Wb,Keep.
assert(Fit:w2n base+n*16<dimword 64) by(change(w2n heap_limit) with 2952790016 in Cap;change(dimword 64) with 18446744073709551616;lia).
destruct(withdrawal_slot_position base n j Lt Fit) as(P & Q).
split.
- intros k K;destruct(N.eq_dec k j) as[->|Diff].
+ exists hp,size;auto.
+ assert(Kj:k<j) by lia;destruct(Prior k Kj) as(buf & len & Lo & Hi & Width & A & D).
destruct(withdrawal_slot_position base n k ltac:(lia) Fit) as(X & Y).
exists buf,len;split;[exact Lo|split;[lia|split;[exact Width|]]].
split;[rewrite Keep;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|
rewrite Keep;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[exact G|split;[exact Grow|split;[exact Limit|split;[exact It|]]]].
intros a Low;apply Keep;[lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End Qzb3d.

Module Qzb3e.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qza33 Qza32 Qza30 Qza31 Qzb3d Qz9b Qz1a0.
Definition request_prefix {F}(s:state 64 F)(base:word 64)(filled top:N):=
forall k,k<filled ->exists buf size,w2n base+80<=w2n buf /\ 1<=w2n size /\w2n buf+w2n size<=top /\
memory s(withdrawal_slot base k)=Word buf /\memory s(withdrawal_slot base k+n2w 8)%w=Word size.
Theorem request_row_prefix {F}(s t:state 64 F)base hp n:
mapped s ->has_word s(strlit "arr")base ->has_word s(strlit "n")(n2w n) ->n<5 ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n base+80<=w2n hp ->request_prefix s base n(w2n hp) ->
evaluate(request_array_row,s)=(None,t) ->
exists next count,n<=count<=n+1 /\has_word t(strlit "n")(n2w count) /\request_prefix t base count(w2n next) /\
heap_ptr_at t next /\w2n hp<=w2n next<=w2n heap_limit /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros M Arr Nn Count H Cap Room Prefix Run.
destruct(request_row_choice s t base (n2w n) M Arr Nn Run)as(b & v & Mb & Mem & G & Ab & Nb & If & Mt & Gt & Transfer).
destruct(if_or_skip _ _ _ _ If)as[(w & _ & _ & Blob)| ->].
2:{ exists hp,n;split;[lia|split;[exact(Transfer _ Nb)|split;[unfold request_prefix;rewrite Mt,Mem;exact Prefix|]]].
split;[unfold heap_ptr_at;rewrite Gt,G;exact H|split;[lia|rewrite Gt,G,Mt,Mem;auto]]. }
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite G;exact H).
destruct(active_request_blob b v hp base (n2w n) Mb Hb Cap Ab Nb Blob)as(len & next & Size & Limit & Gv & Nv & Wa & Wb & Keep).
rewrite word_add_n2w in Nv;rewrite word_mul_n2w in Wa,Wb,Keep;fold(withdrawal_slot base n)in Wa,Wb,Keep.
assert(Fit:w2n base+5*16<dimword 64)by(change(w2n heap_limit)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia).
destruct(withdrawal_slot_position base 5 n Count Fit)as(P & Q).
exists next,(n+1);split;[lia|split;[exact(Transfer _ Nv)|split]].
- intros k K;rewrite Mt;destruct(N.eq_dec k n)as[->|Diff].
+ exists hp,(len+n2w 1)%w;assert(S:w2n(len+n2w 1)%w=w2n len+1)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
split;[exact Room|split;[lia|split;[lia|auto]]].
+ destruct(Prefix k ltac:(lia))as(ptr & sz & Lo & One & End & A & D).
destruct(withdrawal_slot_position base 5 k ltac:(lia) Fit)as(X & Y).
exists ptr,sz;split;[exact Lo|split;[exact One|split;[lia|]]].
split;[rewrite Keep,Mem;[exact A|lia|intro Eq;rewrite Eq in X;lia|intro Eq;rewrite Eq in X;lia]|
rewrite Keep,Mem;[exact D|lia|intro Eq;rewrite Eq in Y;lia|intro Eq;rewrite Eq in Y;lia]].
- split;[unfold heap_ptr_at;rewrite Gt,Gv,FLOOKUP_UPDATE;reflexivity|split;[lia|split]].
+ intros key K;rewrite Gt,Gv,FLOOKUP_UPDATE,G;destruct(decide _);congruence || reflexivity.
+ intros a L;rewrite Mt,Keep,Mem;[reflexivity|lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End Qzb3e.

Module Qzb3f.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz344 Qz3c6 Qz422 Qz663 Qzfe Qza2.
Definition sha_state_words:list N:=[0;8;16;24;32;40;48;56].
Definition sha_state_code (block:bool):=function_body(if block then guestFn_sha256_block else guestFn_sha256_state_init).
Example sha_state_checked block:writes_local_slots(strlit "stp")sha_state_words(sha_state_code block)=true /\
Qzfe.globals_check no_reads(sha_state_code block)=true.
Proof. destruct block;vm_compute;auto. Qed.
Example sha_be32_checked:byte_output_check(strlit "p")4(function_body guestFn_st_be32)=true /\
Qzfe.globals_check no_reads(function_body guestFn_st_be32)=true.
Proof. vm_compute;auto. Qed.
Lemma sha_state_frame {F} block(s t:state 64 F)ptr ret:
code s=guest_table ->has_word s(strlit "stp")ptr ->w2n ptr+64<=dimword 64 ->
evaluate(sha_state_code block,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\unchanged_around_bytes s t(w2n ptr)64.
Proof.
intros C P Fit E;destruct(sha_state_checked block)as(W & G).
split;[exact(Qzfe.globals_check_sound no_reads (fun f (H:no_reads f=true)=>False_rect _ ltac:(discriminate)) _ G s t _ C E)|].
intros a Sep;assert(Avoid:forall i,In i sha_state_words ->a<>(ptr+n2w i)%w).
{ intros off Inside Eq;assert(B:off<=56)by(unfold sha_state_words in Inside;cbn in Inside;intuition lia).
subst a;rewrite frame_slot_offset in Sep by lia;lia. }
exact(proj2(local_slots_sound _ _ _ W s t _ ptr a P Avoid (or_intror(ex_intro _ _ eq_refl)) E)).
Qed.


Lemma sha_be32_frame {F}(s t:state 64 F)ptr r:
code s=guest_table ->has_word s(strlit "p")ptr ->w2n ptr+4<=dimword 64 ->
evaluate(function_body guestFn_st_be32,s)=(r,t) ->globals t=globals s /\unchanged_around_bytes s t(w2n ptr)4.
Proof.
intros C P Fit E;destruct sha_be32_checked as(W & G);split.
- exact(Qzfe.globals_check_sound no_reads (fun f (H:no_reads f=true)=>False_rect _ ltac:(discriminate)) _ G s t r C E).
- intros a Sep;exact(proj1(byte_output_sound _ _ _ W s t ptr r a P Fit Sep E)).
Qed.
End Qzb3f.

Module Qzb40.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3f Qz122 Qz7c Qz11 Qzc7 Qz22 Qz5cd.
Definition sha_blocks_guard:exp 64:=Cmp asm.NotLower(loc "len")(increment(strlit "i")(n2w 64)).
Definition sha_blocks:=While sha_blocks_guard sha_step.

Lemma sha_compress_call {F}(s t:state 64 F)src ptr:
code s=guest_table ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->
evaluate(discard "sha256_block"[Var Global(strlit "sha_st");src],s)=(None,t) ->
globals t=globals s /\unchanged_around_bytes s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & B & _ & ->).
cbn[OPT_MMAP eval]in Args;rewrite P in Args;destruct(eval s src)as[w|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "sha256_block")=Some([(strlit "stp",One);(strlit "blk",One)],(function_body guestFn_sha256_block,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(sha_state_frame true en z ptr val C eq_refl Fit B)end.
Qed.
Lemma sha_guard_value {F}(s:state 64 F)n i:
has_word s(strlit "len")(n2w n) ->has_word s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->
eval s sha_blocks_guard=Some(ValWord(if i+64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Le Fit;unfold sha_blocks_guard;cbn[eval loc];rewrite(increment_eval _ _ _ _ I),N,word_add_n2w.
cbn[asm.word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia.
destruct(N.ltb_spec n(i+64)),(N.leb_spec(i+64)n);try lia;reflexivity.
Qed.
Theorem sha_completed_blocks {F}(s t:state 64 F)ptr n i:
code s=guest_table ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->
has_word s(strlit "len")(n2w n) ->has_word s(strlit "i")(n2w i) ->i<=n ->n+64<dimword 64 ->
evaluate(sha_blocks,s)=(None,t) ->
exists j,has_word t(strlit "i")(n2w j) /\j<=n /\n-j<64 /\globals t=globals s /\
(forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\unchanged_around_bytes s t(w2n ptr)64.
Proof.
remember(n-i)as rem;revert s i Heqrem;induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros s i -> C P Fit N I Le Bound E;unfold sha_blocks in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(sha_guard_value s n i N I Le Bound)in E.
destruct(N.leb_spec(i+64)n)as[More|Done].
2:{ injection E as <-;exists i;split;[exact I|split;[exact Le|split;[lia|split;[reflexivity|split;[auto|intros a _;reflexivity]]]]]. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(sha_step,dec_clock s))as[[r|]u]eqn:Row in E.
{ pose proof(byte_flow_sound sha_step eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction. }
destruct(seq_done _ _ _ _ Row)as(v & Call & Inc).
destruct(sha_compress_call (dec_clock s) v hash_ptr ptr C P Fit Call)as(G & W).
pose proof(discard_call_locals _ _ _ _ Call)as L.
assert(Iv:has_word v(strlit "i")(n2w i))by(unfold has_word;rewrite L;exact I).
destruct(assignment_state _ _ _ _ Inc)as(x & Add & ->);rewrite(increment_eval _ _ _ _ Iv),word_add_n2w in Add;injection Add as <-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+64)))v)in *.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k)by(intros k K;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;destruct(decide _);congruence || reflexivity).
assert(Iz:has_word next(strlit "i")(n2w(i+64)))by reflexivity.
assert(Pz:FLOOKUP(globals next)(strlit "sha_st")=Some(ValWord ptr))by(change(FLOOKUP(globals v)(strlit "sha_st")=Some(ValWord ptr));rewrite G;exact P).
destruct(IH (n-(i+64))ltac:(lia) next (i+64) eq_refl (eq_trans(evaluate_code_invariant _ _ _ _ Row) C) Pz Fit
ltac:(unfold has_word;rewrite Names by discriminate;exact N) Iz More Bound E)as(j & J & B & R & Gt & Keys & Wt).
exists j;split;[exact J|split;[exact B|split;[exact R|split;[exact(eq_trans Gt G)|split]]]].
- intros k K;exact(eq_trans(Keys k K)(Names k K)).
- intros a Sep;exact(eq_trans(Wt a Sep)(W a Sep)).
Qed.
End Qzb40.

Module Qzb41.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3f Qz11 Qzc7 Qz9d Qz8b Qz22 Qz5cd Qz99.
Definition sha_finish_loop:=match function_body guestFn_sha256_finish with Dec _ _ _ (Seq p _)=>p|_=>Skip end.
Definition sha_finish_row:=match sha_finish_loop with While _ p=>p|_=>Skip end.

Lemma be32_discard {F}(s t:state 64 F) dest value ptr:
code s=guest_table ->eval s dest=Some(ValWord ptr) ->w2n ptr+4<=dimword 64 ->
evaluate(discard "st_be32"[dest;value],s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t(w2n ptr)4.
Proof.
intros C D Fit Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & B & _ & ->).
change(OPT_MMAP(eval s)[dest;value]=Some vs) in Args;cbn[OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value)as[w|]in Args;[injection Args as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "st_be32")=Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be32,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
split;[reflexivity|];lazymatch type of B with evaluate(_,?en)=_=>exact(sha_be32_frame en z ptr _ C eq_refl Fit B)end.
Qed.

Lemma sha_finish_rows {F}(s t:state 64 F) out j:
code s=guest_table ->has_word s(strlit "out")out ->has_word s(strlit "i")(n2w j) ->j<=8 ->w2n out+32<=dimword 64 ->
evaluate(sha_finish_loop,s)=(None,t) ->globals t=globals s /\unchanged_around_bytes s t(w2n out)32.
Proof.
revert j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> j C Out I J Fit Run.
set(g:=Cmp asm.Less(loc "i")(Const(n2w 8)):exp 64).
change(evaluate(While g sha_finish_row,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run;destruct(negb _)eqn:On;[|injection Run as <-;split;[reflexivity|intros a _;reflexivity]].
assert(Lt:j<8)by(destruct(N.eq_dec j 8)as[->|Ne];[unfold g in G;cbn[eval loc]in G;rewrite I in G;change(Some(@ValWord 64(n2w 0))=Some(ValWord w))in G;injection G as <-;discriminate On|lia]).
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(sha_finish_row,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(byte_flow_sound sha_finish_row eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(seq_done _ _ _ _ Step)as(u & Call & Inc).
pose proof(indexed_eval (dec_clock s)(strlit "out")(strlit "i")out(n2w j)4 Out I)as D.
unfold indexed_word in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(out+n2w(j*4))%w=w2n out+j*4)by(apply frame_slot_offset;lia).
lazymatch type of Call with evaluate(panLang.Call _ _ [?de;?val],_)=_=>destruct(be32_discard (dec_clock s) u de val (out+n2w(j*4))%w C D ltac:(lia) Call)as(L & Gu & Frame)end.
destruct(assignment_state _ _ _ _ Inc)as(v & Add & ->);cbn[eval OPT_MMAP]in Add;rewrite L,I in Add;injection Add as <-.
set(next:=set_var _ _ u)in *.
assert(Iz:has_word next(strlit "i")(n2w(j+1)))by(unfold next,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(proj1 WORD_ADD_0),word_add_n2w;reflexivity).
assert(Oz:has_word next(strlit "out")out)by(unfold next,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact Out).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock next<=clock s-1)in Spent.
destruct(IH(clock next)ltac:(lia) next eq_refl (j+1) (eq_trans(evaluate_code_invariant _ _ _ _ Step)C) Oz Iz ltac:(lia) Fit Run)as(Gt & W).
split;[exact(eq_trans Gt Gu)|intros a Sep;rewrite W by exact Sep;apply Frame;lia].
Qed.
Theorem sha_finish_frame {F}(s t:state 64 F)out ret:
code s=guest_table ->has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_sha256_finish,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\unchanged_around_bytes s t(w2n out)32.
Proof.
intros C Out Fit E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v & fin & [= <-] & Run & ->).
set(head:=set_var _ _ s)in Run.
destruct(Qzc7.seq_return_after sha_finish_loop _ head fin ret (fun x y v X=>byte_flow_sound sha_finish_loop eq_refl x y _ X) Run)as(u & Loop & End).
assert(O:has_word head(strlit "out")out)by(unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
destruct(encoding_return u fin (Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
exact(sha_finish_rows head u out 0 C O eq_refl ltac:(lia) Fit Loop).
Qed.
End Qzb41.

Module Qzb42.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3f Qzb41 Qzb40 Qz1e4 Qz1ff Qz11 Qz22 Qzc7.
Definition sha_global k:exp 64:=Var Global(strlit k).
Definition sha_length_address:exp 64:=Op asm.Sub[Op asm.Add[sha_global "sha_pad";loc "total"];Const(n2w 8)].
Definition sha_length_value:exp 64:=panLang.Shift ast.Lsl(loc "len")(Const(n2w 3)).
Definition sha_compress src:=discard "sha256_block"[sha_global "sha_st";src].
Definition sha_second_block:=If(Cmp asm.Equal(loc "total")(Const(n2w 128)))
(sha_compress(Op asm.Add[sha_global "sha_pad";Const(n2w 64)]))Skip.
Definition sha_finish_call:=discard "sha256_finish"[sha_global "sha_st";loc "out"].
Definition sha_final_blocks:=Seq(discard "st_be64"[sha_length_address;sha_length_value])
(Seq(sha_compress(sha_global "sha_pad"))(Seq sha_second_block(Seq sha_finish_call(panLang.Return(Const(n2w 0)))))).
Definition outside_bytes (a p:word 64)n:=w2n a+8<=w2n p \/ w2n p+n<=w2n a.
Definition sha_outside a st pad out:=outside_bytes a st 64 /\outside_bytes a pad 128 /\outside_bytes a out 32.
Definition sha_globals {F}(s:state 64 F)(st pad:word 64):=
FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "sha_pad")=Some(ValWord pad).
Lemma sha_finish_discard {F}(s t:state 64 F)out:
code s=guest_table ->has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(sha_finish_call,s)=(None,t) ->
globals t=globals s /\unchanged_around_bytes s t(w2n out)32.
Proof.
intros C O Fit E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & B & _ & ->).
change(OPT_MMAP(eval s)[sha_global "sha_st";loc "out"]=Some vs)in Args;cbn[OPT_MMAP eval loc sha_global]in Args;rewrite O in Args;destruct(FLOOKUP(globals s)(strlit "sha_st"));[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "sha256_finish")=Some([(strlit "stp",One);(strlit "out",One)],(function_body guestFn_sha256_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(sha_finish_frame en z out val C eq_refl Fit B)end.
Qed.

Lemma sha_final_blocks_frame {F}(s t:state 64 F)st pad out total ret:
code s=guest_table ->sha_globals s st pad ->has_word s(strlit "total")(n2w total) ->has_word s(strlit "out")out ->
(total=64 \/total=128) ->w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(sha_final_blocks,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,sha_outside a st pad out ->memory t a=memory s a.
Proof.
intros C (St & Pad) Tot O Size StFit PadFit OutFit Run.
assert(D:eval s sha_length_address=Some(ValWord((pad+n2w total)-n2w 8)%w)).
{ unfold sha_length_address;cbn[eval OPT_MMAP loc sha_global];rewrite Pad,Tot;change(Some(ValWord((pad+(n2w total+n2w 0))-n2w 8)%w)=Some(ValWord((pad+n2w total)-n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(P:w2n((pad+n2w total)-n2w 8)%w=w2n pad+total-8).
{ assert(B:w2n(pad+n2w total)%w=w2n pad+total)by(apply frame_slot_offset;lia).
rewrite word_sub_w2n by(apply WORD_LS;rewrite B;change(w2n(n2w 8:word 64))with 8;lia);rewrite B;reflexivity. }
destruct(call_store_range _ _ _ _ _ _ _ ret _ (w2n pad) 128 store64_lookup C D
(fun en last rv Ce Arg E=>st_be64_writes en last _ rv (w2n pad)128 Ce Arg ltac:(lia) ltac:(lia) ltac:(lia) E) Run)
as(u & Lu & Cu & (Gu & Wu) & Rest).
destruct(returning_sequence (sha_compress(sha_global "sha_pad")) _ u t ret eq_refl Rest)as(v & First & More).
destruct(sha_compress_call u v _ st Cu ltac:(rewrite Gu;exact St) StFit First)as(Gv & Wv).
destruct(returning_sequence sha_second_block _ v t ret eq_refl More)as(z & Second & Tail).
assert(Cv:code v=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ First);exact Cu).
assert(Sv:FLOOKUP(globals v)(strlit "sha_st")=Some(ValWord st))by(rewrite Gv,Gu;exact St).
assert(SecondFrame:locals z=locals v /\globals z=globals v /\unchanged_around_bytes v z(w2n st)64).
{ destruct(if_or_skip _ _ _ _ Second)as[(w & _ & _ & Call)| ->];[split;[exact(discard_call_locals _ _ _ _ Call)|exact(sha_compress_call _ _ _ st Cv Sv StFit Call)]|split;[reflexivity|split;[reflexivity|intros a _;reflexivity]]]. }
destruct SecondFrame as(Lz & Gz & Wz).
destruct(returning_sequence sha_finish_call _ z t ret eq_refl Tail)as(q & Finish & End).
assert(Oz:has_word z(strlit "out")out)by(unfold has_word;rewrite Lz,(discard_call_locals _ _ _ _ First),Lu;exact O).
destruct(sha_finish_discard z q out (eq_trans(evaluate_code_invariant _ _ _ _ Second)Cv) Oz OutFit Finish)as(Gq & Wq).
destruct(encoding_return q t (Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
split;[change(globals q=globals s);congruence|intros a (A & B & Fout);change(memory q a=memory s a);rewrite Wq,Wz,Wv,Wu;assumption || reflexivity].
Qed.
End Qzb42.

Module Qzb43.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb42 Qz11 Qz422 Qz1b8 Qzfe Qz355 Qz3b0 Qz22 Qz99.
Definition sha_pad_global:=sha_global "sha_pad".
Definition sha_total_test:=If(Cmp asm.NotLower(loc "rem")(Const(n2w 56)))
(Assign Local(strlit "total")(Const(n2w 128)))Skip.
Definition sha_tag_address:exp 64:=Op asm.Add[sha_pad_global;loc "rem"].
Definition sha_pad_body:=Seq(discard "memzero"[sha_pad_global;Const(n2w 128)])
(Seq(discard "memcpy"[sha_pad_global;Op asm.Add[loc "p";loc "i"];loc "rem"])
(Seq(StoreByte sha_tag_address(Const(n2w 128)))
(Dec(strlit "total")One(Const(n2w 64))(Seq sha_total_test sha_final_blocks)))).

Theorem sha_pad_frame {F}(s t:state 64 F)st pad out n ret:
mapped s ->sha_globals s st pad ->has_word s(strlit "rem")(n2w n) ->n<64 ->has_word s(strlit "out")out ->
w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(sha_pad_body,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,sha_outside a st pad out ->memory t a=memory s a.
Proof.
intros M (St & Pad) Rem Small O StFit PadFit OutFit E.
destruct(returning_sequence (discard "memzero" _) _ s t ret eq_refl E)as(u & Zero & R).
destruct(dynamic_clear_range s u sha_pad_global (Const(n2w 128)) pad 128 (proj1 M) Pad eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Zero)as(Lu & Gu & Wu).
set(copy:=discard "memcpy"[sha_pad_global;Op asm.Add[loc "p";loc "i"];loc "rem"]).
destruct(returning_sequence copy _ u t ret eq_refl R)as(v & Copy & R2).
assert(Cu:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Zero);exact(proj1 M)).
assert(Pu:eval u sha_pad_global=Some(ValWord pad))by(change(FLOOKUP(globals u)(strlit "sha_pad")=Some(ValWord pad));rewrite Gu;exact Pad).
assert(Ru:eval u(loc "rem")=Some(ValWord(n2w n)))by(change(FLOOKUP(locals u)(strlit "rem")=Some(ValWord(n2w n)));rewrite Lu;exact Rem).
pose proof(Qz422.copy_call_range u v sha_pad_global (Op asm.Add[loc "p";loc "i"])(loc "rem")pad n Cu Pu Ru ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Copy)as Wv.
assert(Gv:globals v=globals u)by(exact(Qzfe.globals_check_sound _ copy_globals_env copy eq_refl u v _ Cu Copy)).
pose proof(discard_call_locals _ _ _ _ Copy)as Lv.
destruct(after_byte_store _ _ _ _ _ _ R2)as(z & Tag & R3).
assert(TagAddr:eval v sha_tag_address=Some(ValWord(pad+n2w n)%w)).
{ unfold sha_tag_address;cbn[eval OPT_MMAP sha_pad_global sha_global loc];rewrite Gv,Gu,Lv,Lu,Pad,Rem;change(Some(ValWord(pad+(n2w n+n2w 0))%w)=Some(ValWord(pad+n2w n)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Pos:w2n(pad+n2w n)%w=w2n pad+n)by(apply frame_slot_offset;lia).
destruct(byte_write_range sha_tag_address (Const(n2w 128)) v z _ (w2n pad)128 TagAddr ltac:(lia) Tag)as(Lz & Gz & Wz).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(value & fin & [= <-] & R4 & ->).
set(head:=set_var(strlit "total")(ValWord(n2w 64))z)in R4.
destruct(returning_sequence sha_total_test sha_final_blocks head fin ret eq_refl R4)as(q & Test & End).
assert(Tested:exists total,(total=64 \/total=128) /\has_word q(strlit "total")(n2w total) /\globals q=globals z /\memory q=memory z /\has_word q(strlit "out")out).
{ destruct(if_or_skip _ _ _ _ Test)as[(w & _ & _ & A)| ->].
- destruct(assignment_state _ _ _ _ A)as(x & [= <-] & ->);exists 128;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lz,Lv,Lu;exact O.
- exists 64;split;[auto|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lz,Lv,Lu;exact O. }
destruct Tested as(total & Sz & Tq & Gq & Mq & Oq).
assert(Cq:code q=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Test);change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Tag),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
assert(Sq:sha_globals q st pad)by(unfold sha_globals;rewrite Gq,Gz,Gv,Gu;auto).
destruct(sha_final_blocks_frame q fin st pad out total ret Cq Sq Tq Oq Sz StFit PadFit OutFit End)as(Gf & Wf).
split;[change(globals fin=globals s);congruence|intros a Sep;change(memory fin a=memory s a);rewrite Wf by exact Sep;rewrite Mq].
destruct Sep as(_ & PadSep & _);unfold outside_bytes in PadSep;rewrite Wz,Wv,Wu;lia || reflexivity.
Qed.
End Qzb43.

Module Qzb44.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3f Qzb40 Qzb42 Qzb43 Qz122 Qz11 Qzc7 Qz99 Qz22 Qz5cd Qz3c6 Qz422.
Definition sha_init_call:=discard "sha256_state_init"[sha_global "sha_st"].
Lemma sha_init_frame {F}(s t:state 64 F)ptr:
code s=guest_table ->FLOOKUP(globals s)(strlit "sha_st")=Some(ValWord ptr) ->w2n ptr+64<=dimword 64 ->
evaluate(sha_init_call,s)=(None,t) ->globals t=globals s /\unchanged_around_bytes s t(w2n ptr)64.
Proof.
intros C P Fit Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & B & _ & ->).
change(OPT_MMAP(eval s)[sha_global "sha_st"]=Some vs)in Args;cbn[OPT_MMAP eval sha_global]in Args;rewrite P in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "sha256_state_init")=Some([(strlit "stp",One)],(function_body guestFn_sha256_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of B with evaluate(_,?en)=_=>exact(sha_state_frame false en z ptr val C eq_refl Fit B)end.
Qed.

Theorem sha256_frame {F}(s t:state 64 F) st pad out n ret:
mapped s ->sha_globals s st pad ->has_word s(strlit "out")out ->has_word s(strlit "len")(n2w n) ->n+64<dimword 64 ->
w2n st+64<=dimword 64 ->w2n pad+128<dimword 64 ->w2n out+32<=dimword 64 ->
evaluate(function_body guestFn_sha256,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,sha_outside a st pad out ->memory t a=memory s a.
Proof.
intros M (St & Pad) O Len Small StFit PadFit OutFit E.
destruct(returning_sequence sha_init_call _ s t ret eq_refl E)as(u & Init & Rest).
destruct(sha_init_frame s u st (proj1 M) St StFit Init)as(Gu & Wu);pose proof(discard_call_locals _ _ _ _ Init)as Lu.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v & fin & [= <-] & Phase & ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qzc7.seq_return_after sha_blocks _ head fin ret (fun x y v X=>byte_flow_sound sha_blocks eq_refl x y _ X) Phase)as(z & Blocks & After).
assert(Mh:mapped head)by(exact(mapped_preserved _ _ _ _ Init M)).
assert(LenH:has_word head(strlit "len")(n2w n))by(unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Len).
assert(StH:FLOOKUP(globals head)(strlit "sha_st")=Some(ValWord st))by(change(FLOOKUP(globals u)(strlit "sha_st")=Some(ValWord st));rewrite Gu;exact St).
destruct(sha_completed_blocks head z st n 0 (proj1 Mh) StH StFit LenH eq_refl ltac:(lia) Small Blocks)
as(j & Iz & Le & R & Gz & Keys & Wz).
assert(Nz:has_word z(strlit "len")(n2w n))by(unfold has_word;rewrite Keys by discriminate;exact LenH).
destruct(returned_decl _ _ _ _ _ _ _ After)as(value & last & V & Body & ->).
cbn[eval OPT_MMAP]in V;rewrite Iz,Nz in V;change(Some(ValWord((n2w n:word 64)-n2w j)%w)=Some value)in V;
rewrite <-n2w_sub in V by lia;injection V as <-.
set(b:=set_var(strlit "rem")(ValWord(n2w(n-j)))z)in Body.
assert(Gb:sha_globals b st pad)by(unfold sha_globals;change(globals b)with(globals z);rewrite Gz;change(globals head)with(globals u);rewrite Gu;auto).
assert(Ob:has_word b(strlit "out")out)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Keys by discriminate;unfold head;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact O).
destruct(sha_pad_frame b last st pad out (n-j)ret (mapped_preserved _ _ _ _ Blocks Mh) Gb eq_refl R Ob StFit PadFit OutFit Body)as(Gf & Wf).
split;[exact(eq_trans Gf(eq_trans Gz Gu))|intros a Sep;change(memory last a=memory s a);rewrite Wf by exact Sep].
change(memory z a=memory s a);rewrite Wz by exact(proj1 Sep);exact(Wu a(proj1 Sep)).
Qed.
End Qzb44.

Module Qzb45.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz257 Qz428 Qz45c Qz45a Qzed Qzaf Qz9b Qz1e Qzd Qz1d1 Qz2c1 Qz1e2 Qz11 Qzc7.
Import Qzb Qz45d Qzb0 Qz3d7 Qz3d4 Qz429 Qz3c6 Qzd5 Qz422.
Local Opaque evaluate guest_table.
Import Qzb42 Qz45e Qz1a0.
Lemma sha_initial_globals {F} (s t:state 64 F) hp:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(sha_start,s)=(None,t) ->
sha_globals t hp (heap_next hp(n2w 64)).
Proof.
intros C Hp Hi E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I) as (vs & pc & ls & sh & rv & z & Args & L & B & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "sha256_init")=Some([],(function_body guestFn_sha256_init,One))) by (vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L) as ->.
lazymatch type of B with evaluate(_,?e)=_=>set(entry:=e) in * end.
destruct(returning_sequence(allocate_global_bytes(strlit "sha_st")64) _ entry z rv eq_refl B) as (a & A & E1).
destruct(returning_sequence(allocate_global_bytes(strlit "sha_pad")128) _ a z rv eq_refl E1) as (b & P & End).
destruct(allocate_global_layout entry a _ 64 hp C Hp Hi eq_refl A) as (_ & Hi1 & _ & G).
set(next:=heap_next hp(n2w 64)).
assert(Ha:FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord next)) by (rewrite G,!FLOOKUP_UPDATE;reflexivity).
destruct(allocate_global_layout a b _ 128 next (eq_trans(evaluate_code_invariant _ _ _ _ A) C) Ha Hi1 eq_refl P) as (_ & _ & _ & G2).
destruct(encoding_return b z (panLang.Const(n2w 0))(n2w 0) rv eq_refl End) as (-> & ->).
unfold sha_globals;cbn [set_locals empty_locals globals];rewrite G2,G,!FLOOKUP_UPDATE;split;reflexivity.
Qed.
Definition after_sha_init(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "sha256_init")).
Definition sha_runtime:=Seq sponge_start after_sponge_startup.
Example sha_runtime_checks:
List.forallb(entry_ok(strlit "sha_st")after_sha_init)(functions guestAst)=true /\
List.forallb(entry_ok(strlit "sha_pad")after_sha_init)(functions guestAst)=true /\
keeps_key(strlit "sha_st")after_sha_init sha_runtime=true /\keeps_key(strlit "sha_pad")after_sha_init sha_runtime=true.
Proof. vm_compute;auto. Qed.
Definition sha_state_address:word 64:=n2w sourceBase.
Definition sha_pad_address:=heap_next sha_state_address(n2w 64).
Example sha_buffers_before_sponge:w2n sha_state_address+64<=w2n sponge_frontier /\w2n sha_pad_address+128<=w2n sponge_frontier.
Proof. vm_compute;split;discriminate. Qed.
Theorem fixed_sha_runtime {F}(s a b:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->evaluate(first_initializer,s)=(None,a) ->evaluate(sha_start,a)=(None,b) ->
forall p u,reached sha_runtime b p u ->sha_globals u sha_state_address sha_pad_address.
Proof.
intros M Base Mem Sha p u Path;pose proof(mapped_preserved _ _ _ _ Mem M)as Ma;pose proof(mapped_preserved _ _ _ _ Sha Ma)as Mb.
pose proof(mem_start_pointer s a (proj1 M) Mem)as Hp;rewrite Base in Hp.
destruct(sha_initial_globals a b sha_state_address (proj1 Ma) Hp ltac:(vm_compute;discriminate) Sha)as(St & Pad).
destruct sha_runtime_checks as(A & B & C & D).
unfold sha_globals;rewrite(proj2(reached_keeps_key _ _ A sha_runtime b p u (proj1 Mb) C Path)),(proj2(reached_keeps_key _ _ B sha_runtime b p u (proj1 Mb) D Path));auto.
Qed.
End Qzb45.

Module Qzb46.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb44 Qzb42 Qzb45 Qz45e Qz11 Qzc7.
Import Parameters.
Definition above_sha_before(floor:word 64)(a:word 64):=w2n sponge_frontier<=w2n a /\w2n a+8<=w2n floor.
Lemma sha_discard_outside {F}(s t:state 64 F)src len dest out floor:
mapped s ->sha_globals s sha_state_address sha_pad_address ->
(forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->
w2n out+32<=dimword 64 ->
evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->
globals t=globals s /\forall a,above_sha_before floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M S Len D Fit E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Run & _ & ->).
cbn[OPT_MMAP]in Args;destruct(eval s src)as[p|]in Args;[|discriminate Args];destruct(eval s len)as[v|]eqn:V in Args;[|discriminate Args];rewrite D in Args;injection Args as <-.
destruct(Len v V)as(n & -> & Bound).
assert(Fn:FLOOKUP guest_table(strlit "sha256")=Some([(strlit "p",One);(strlit "len",One);(strlit "out",One)],(function_body guestFn_sha256,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(sha256_frame en z sha_state_address sha_pad_address out n val M S eq_refl eq_refl Bound ltac:(vm_compute;discriminate) ltac:(vm_compute;reflexivity) Fit Run)as(G & Frame)end.
split;[exact G|intros a (Above & Before) Apart;apply Frame;unfold sha_outside,outside_bytes;destruct sha_buffers_before_sponge as(A & B);repeat split;[right;lia|right;lia|exact Apart]].
Qed.
Lemma sha_discard_older {F}(s t:state 64 F)src len dest out floor:
mapped s ->sha_globals s sha_state_address sha_pad_address ->
(forall v,eval s len=Some v ->exists n,v=ValWord(n2w n) /\n+64<dimword 64) ->eval s dest=Some(ValWord out) ->
w2n floor<=w2n out ->w2n out+32<=dimword 64 ->
evaluate(discard "sha256"[src;len;dest],s)=(None,t) ->
globals t=globals s /\forall a,above_sha_before floor a ->memory t a=memory s a.
Proof.
intros M S Len D Low Fit E;destruct(sha_discard_outside s t src len dest out floor M S Len D Fit E)as(G & W).
split;[exact G|intros a R;apply W;[exact R|left;unfold above_sha_before in R;lia]].
Qed.
End Qzb46.

Module Qzb47.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Definition request_hash_loop:=match function_body guestFn_compute_requests_hash with
|DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq p _)))=>p|_=>Skip end.
Definition hash_descriptor_row:=match request_hash_loop with While _ row=>row|_=>Skip end.
Definition hash_slot_len:exp 64:=Op asm.Add[loc "arr";Panop Mul[loc "i";Const(n2w 16)];Const(n2w 8)].
Theorem request_sha_row {F}(s t:state 64 F) base cat n j:
mapped s ->sha_globals s sha_state_address sha_pad_address ->has_word s(strlit "arr")base ->has_word s(strlit "cat")cat ->
has_word s(strlit "i")(n2w j) ->j<n<=5 ->w2n cat+n*32+8<=w2n heap_limit ->
request_prefix s base n(w2n cat) ->evaluate(hash_descriptor_row,s)=(None,t) ->
globals t=globals s /\(forall a,above_sha_before cat a ->memory t a=memory s a).
Proof.
intros M SG A C I (Lt & Small) Fit Prefix E.
destruct(seq_done _ _ _ _ E)as(u & Run & Inc).
destruct(Prefix j Lt)as(buf & len & Lo & Nonempty & Bound & _ & Ln).
assert(LAddr:eval s hash_slot_len=Some(ValWord(withdrawal_slot base j+n2w 8)%w)).
{ unfold hash_slot_len;cbn[eval OPT_MMAP loc];rewrite A,I.
change(Some(ValWord(base+(n2w j*n2w 16+n2w 8))%w)=Some(ValWord(withdrawal_slot base j+n2w 8)%w));unfold withdrawal_slot;rewrite WORD_ADD_ASSOC,word_mul_n2w;reflexivity. }
assert(Len:forall v,eval s(panLang.Load One hash_slot_len)=Some v ->exists l,v=ValWord(n2w l) /\l+64<dimword 64).
{ intros v V;destruct(scalar_load_word s _ v V)as(w & ->);pose proof(read_cell_word _ _ _ _ LAddr V)as Eq;rewrite Ln in Eq;injection Eq as <-.
exists(w2n len);rewrite n2w_w2n;split;[reflexivity|change(w2n heap_limit)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia]. }
pose proof(indexed_eval s(strlit "cat")(strlit "i")cat(n2w j)32 C I)as D;unfold indexed_word in D;rewrite word_mul_n2w in D.
assert(Pos:w2n(cat+n2w(j*32))%w=w2n cat+j*32)by(apply frame_slot_offset;change(w2n heap_limit)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Run with evaluate(panLang.Call _ _ [?src;?le;?de],_)=_ =>
destruct(sha_discard_older s u src le de (cat+n2w(j*32))%w cat M SG Len D ltac:(lia)
ltac:(change(w2n heap_limit)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run)as(G & W)end.
destruct(assignment_state _ _ _ _ Inc)as(v & V & ->);split;[exact G|exact W].
Qed.
End Qzb47.

Module Qzb48.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import alignment.
Import Parameters SourceSemantics.
Import Qz3c6 Qz8e9 Qz41f Qz44f Qz405 Qz434.
Definition indexed_value_range(h ptr len:word64):=w2n len<=heapEnd /\
((n2w 0<+len)%w=true ->ordinaryDomain(byte_align ptr) /\w2n sponge_frontier<=w2n(byte_align ptr) /\w2n(byte_align ptr)+8<=w2n h).
Definition trie_value_offset(k:trie_block_kind):option N:=match k with leaf_block=>Some 48|branch_block=>Some 160|_=>None end.
Definition trie_value_cells kinds (live:word64->Prop) (a:word64):=exists n off,live n /\trie_value_offset(kinds n)=Some off /\
(a=(n+n2w off)%w \/a=(n+n2w(off+8))%w).
Definition trie_value_assertion(h:word64)(kinds:word64->trie_block_kind)(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=trie_value_cells kinds live;holds:=fun m=>forall n off,live n ->trie_value_offset(kinds n)=Some off ->
ordinaryDomain(n+n2w off)%w /\ordinaryDomain(n+n2w(off+8))%w /\indexed_value_range h (theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' W H n off In Eq;destruct(H n off In Eq)as(A & B & V);split;[exact A|split;[exact B|]].
rewrite (W(n+n2w off)%w),(W(n+n2w(off+8))%w);[exact V|exists n,off;auto|exists n,off;auto].
Defined.
Lemma leaf_input_from_value_graph {F}(s:state 64 F)h hp live kinds n:
mapped s ->trie_blocks(w2n hp)live kinds ->w2n h<=w2n hp ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(trie_value_assertion h kinds live)(memory s) ->live n ->kinds n=leaf_block ->leaf_input s hp n.
Proof.
intros M (Room & _) Before Graph Values In K;specialize(Room n In);rewrite K in Room;cbn[trie_block_bytes]in Room.
destruct(Graph n In)as(Tag & _);rewrite K in Tag;specialize(Values n 48 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(n+n2w 48)%w /\ordinaryDomain(n+n2w 56)%w /\indexed_value_range h (theWord(memory s(n+n2w 48)%w))(theWord(memory s(n+n2w 56)%w)))in Values.
destruct(memory s(n+n2w 48)%w)as[ptr]eqn:P;destruct(memory s(n+n2w 56)%w)as[len]eqn:L.
destruct Values as(Pd & Ld & Bound & First);change(w2n len<=heapEnd)in Bound.
destruct(first_at_from_domain s ptr len)as(f & Byte);[intro Pos;rewrite(proj2 M);exact(proj1(First Pos))|].
exists ptr,len,f;split;[destruct(memory s n);change(theWord(Word w)=n2w 1)in Tag;cbn[theWord]in Tag;congruence|].
split;[exact Room|split;[exact P|split;[exact L|split;[rewrite(proj2 M);exact Pd|split;[rewrite(proj2 M);exact Ld|split;[exact Byte|split;[intro Pos;exact(N.le_trans _ _ _ (proj2(proj2(First Pos))) Before)|exact Bound]]]]]]].
Qed.
End Qzb48.

Module Qzb49.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qzb0 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz2c0 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Import Qza4d Qzb2b Qza29 Qzb2c Qzb2f Qza2a Qz7d9 Qza17 Qz9f9 Qz3b0 Qza16.
Import Qza14.
Theorem header_transaction_phase input ctxt s0 k pre last hdr dst wd ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start indexed_transactions pre ->evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) ->
allocated_through(w2n hdr)(globals pre) ->sponge_block_table pre hdr ->
has_word pre(strlit "txr")dst ->w2n hdr<=w2n dst ->w2n dst+32<=w2n heap_limit ->has_word pre(strlit "wr")wd ->
lower<=clock last ->exists b,reached indexed_transactions pre after_header_trie b /\evaluate(after_header_trie,b)=(Some(panSem.Return ret),last) /\
has_word b(strlit "wr")wd /\allocated_through(w2n hdr)(globals b) /\
(eval pre(header_load(strlit "pl")40)=Some(ValWord(n2w 0)) ->sponge_block_table b hdr) /\
(unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall h,w2n hdr<=w2n h ->forall en,lower<=clock en ->indexed_encoding_fill_at start h hdr en) ->sponge_block_table b hdr).
Proof.
intros D start At Run Floor Table Dest Low Fit W EndTime;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
rewrite index_transactions_call in Run.
destruct(returning_sequence (Call(Some(None,None))(strlit "build_mpt_indexed")header_trie_args) after_header_trie pre last ret eq_refl Run)as(b & Call & Tail).
assert(Next:reached indexed_transactions pre after_header_trie b)by(rewrite index_transactions_call;eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
assert(Time:lower<=clock b)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Wb:has_word b(strlit "wr")wd)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Call);exact W).
exists b;split;[exact Next|split;[exact Tail|split;[exact Wb|split;[exact(indexed_call_heap_floor pre b header_trie_args (w2n hdr) C Floor Call)|]]]].
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached Qz15.entry_call start(function_body guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact At|rewrite index_transactions_call;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval pre)[header_load(strlit "pl")32;header_load(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval pre(Var Local(strlit "txr")))with(FLOOKUP(locals pre)(strlit "txr"))in Args;rewrite Dest in Args.
destruct(eval pre(header_load(strlit "pl")32))as[arr|]eqn:Array;[|discriminate Args];destruct(eval pre(header_load(strlit "pl")40))as[count|]eqn:Count;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:has_word entry(strlit "out")dst)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
split.
- intros Zero;injection Zero as Z;subst count.
assert(N:has_word entry(strlit "n")(n2w 0))by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Floor as(mark & Heap & Before & Limit).
destruct(empty_index_builder_frame entry mid mark dst rv (path_mapped _ _ _ _ M Enter) Heap Limit N O ltac:(pose proof(w2n_lt heap_limit);lia) Body)as(_ & Globals & Older).
apply(sponge_block_table_frame entry mid hdr hdr Table(N.le_refl _));[apply Globals;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Body))|intros a _ Bound;apply Older;lia].
- intros Prior Saved Fill;exact(timed_returning_indexed_builder_table input ctxt s0 k entry mid hdr dst lower rv D Enter Prior Saved Fill Floor Table O Low ltac:(pose proof(w2n_lt heap_limit);lia) Body ltac:(change(lower<=clock mid)in Time;lia)).
Qed.
End Qzb49.

Module Qzb4a.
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
Import Qz633 Qz9e1.

Import Qza17 Qz1df.
Import Qza29 Qza1a Qz1d1 Qza2a Qza1f Qz3b0 Qz2ef.
Import Qzb2e Qzb2d Qzb2f.
Definition withdrawal_root_binding(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "wr" /\ f=strlit "alloc")|_=>false end.
Definition withdrawal_root_body:=match prefix_target withdrawal_root_binding [] byte_tail with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition withdrawal_root_allocation:=DecCall(strlit "wr")One(strlit "alloc")[panLang.Const(n2w 32)]withdrawal_root_body.
Example withdrawal_root_steps:prefix_target withdrawal_root_binding [] byte_tail=Some withdrawal_root_allocation /\
prefix_target at_tx_trie [strlit "wr"] withdrawal_root_body=Some indexed_transactions /\
forallb(excluded_entry withdrawal_root_binding writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem header_withdrawal_digest_buffer {F}(s t:state 64 F) hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
exists pre last dst,reached payload_header_body s indexed_transactions pre /\
evaluate(indexed_transactions,pre)=(Some(panSem.Return ret),last) /\has_word pre(strlit "wr")dst /\
w2n hdr<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros M H Cap Run;destruct withdrawal_root_steps as(A & B & Closed).
destruct(checked_prefix _ _ _ _ first_byte_site _ _ _ _ _ (reached_root _ _) Run)as(first & lastb & Rb & _ & Byte).
destruct(after_byte_store _ _ _ _ _ _ Byte)as(c & Put & More).
assert(Rc:reached payload_header_body s byte_tail c)by(eapply reached_child;[exact Rb|apply seq_right_run,Put]).
destruct(checked_prefix _ _ _ _ A _ _ _ _ _ Rc More)as(entry & z & At & _ & Body).
assert(Floor:allocated_through(w2n hdr)(globals entry)).
{ destruct payload_floor_checks as(_ & Marks & Pure & No);destruct permanent_sponge_checks as(C & _).
refine(runtime_heap_floor payload_header_body s (w2n hdr) (proj1 M) _ withdrawal_root_binding Closed Marks Pure _ _ entry At eq_refl).
- intros q y args Visit Here;pose proof(excluded_reach _ _ C _ _ _ _ (proj1 M) No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off.
- exists hdr;exact(conj H(conj(N.le_refl _)Cap)). }
destruct Floor as(dst & Ptr & Low & Fit).
destruct(reached_literal_allocation s entry z payload_header_body (strlit "wr") withdrawal_root_body 32 dst ret (path_mapped _ _ _ _ M At) Ptr Fit ltac:(vm_compute;reflexivity) At Body)as(bound & fin & Site & Mb & L & _ & _ & Room & Limit & Tail).
destruct(checked_prefix _ _ _ _ B _ _ _ _ _ Site Tail)as(pre & last & Next & Slots & End).
exists pre,last,dst;split;[exact Next|split;[exact End|split;[|lia]]].
unfold has_word;rewrite(Slots _ (or_introl eq_refl)),L,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem withdrawal_digest_at_reached_transaction_trie {F}(s t pre:state 64 F)hdr ret:
mapped s ->heap_ptr_at s hdr ->w2n hdr<=w2n heap_limit ->
evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->reached payload_header_body s indexed_transactions pre ->
exists dst,has_word pre(strlit "wr")dst /\w2n hdr<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
intros M Hp Cap E Site.
destruct(header_withdrawal_digest_buffer s t hdr ret M Hp Cap E)as(p & last & dst & At & Tail & Facts).
assert(U:p=pre)by(eapply(spine_site_unique at_tx_trie header_trie_leaf (proj1 header_trie_single_site) payload_header_body s p pre indexed_transactions (proj2 header_trie_single_site)(proj1 M) eq_refl);assumption).
subst p;exists dst;exact Facts.
Qed.
End Qzb4a.

Module Qzb4b.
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
Import Qzf Qzd Qzb Qz1e Qz83d Qz83f Qz840 Qz7e Qz5cd Qz843 Qz8e Qz99.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz844 Qz5ca Qzed Qz382 Qz258 Qz171 Qz2c1 Qzc0 Qz96 Qzb0.
Import Qz845.
Import Qz3b0 Qz1d0 Qz641 Qz1d1 Qz1e Qz197 Qz1df Qz1e3 Qzc4 Qz8e Qz12c Qz9d Qz644 Qz1db.
Import Qz1d5 Qza17 Qz648 Qzd5 Qz11 Qz428 Qz2bf.
Import Qza18 Qza19 Qza1a Qz2c0 Qz1a0 Qz9b Qz432.
Import Qza1b Qza1c Qza1d Qza02 Qz45e Qz9af Qz9fa Qz257 Qz2ef.

Example header_keeps_block_key:keeps_key(strlit "bs")after_init_name payload_header_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem payload_copy_older_words {F}(s t:state 64 F) ret hp st pad:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->sponge_block_table s hp ->
keccak_scratch_layout s st pad sponge_frontier ->evaluate(payload_header_body,s)=(Some(panSem.Return ret),t) ->
exists pre last,reached payload_header_body s limit_store_tail pre /\evaluate(limit_store_tail,pre)=(Some(panSem.Return ret),last) /\
has_word pre(strlit "h")hp /\sponge_block_table pre hp /\(forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a).
Proof.
intros M Hp Upper Table (St & Pad & Bounds) Run.
assert(Lo:8<=w2n hp)by(destruct Table as(bs & tab & _ & _ & _ & _ & Bound & _);lia).
change(evaluate(Dec(strlit "pl")One(header_load(strlit "si")0)header_raw_decl,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ (reached_root _ _) Run) as(v & t1 & Read & _ & R1 & E1).
destruct(returning_declaration _ _ _ _ _ _ _ _ _ R1 E1) as(raw & t2 & _ & _ & R2 & E2).
lazymatch type of E2 with evaluate(_,?en)=_=>set(entry:=en) in * end.
destruct(reached_literal_allocation s entry t2 _ (strlit "h") header_record_fields 248 hp ret M Hp Upper eq_refl R2 E2)
as(b & lastb & Rb & Mb & Lb & Memb & Gb & First & Cap1 & Eb).
set(oh:=heap_next hp(n2w 248)) in *.
assert(Hb:has_word b(strlit "h")hp) by(unfold has_word;rewrite Lb,FLOOKUP_UPDATE;reflexivity).
assert(Fit:w2n hp+248<=dimword 64) by(pose proof(w2n_lt oh);lia).
destruct(all_initial_header_fields F b lastb ret hp Mb Hb Lo Fit Eb) as(c & lastc & Rc & Mc & Lc & Gc & Memc & Ec).
assert(Hc:heap_ptr_at c oh) by(unfold heap_ptr_at;rewrite Gc,Gb,FLOOKUP_UPDATE;reflexivity).
change(evaluate(DecCall(strlit "oh")One(strlit "alloc")[panLang.Const(n2w 32)]header_tmp_alloc,c)=(Some(panSem.Return ret),lastc)) in Ec.
destruct(reached_literal_allocation b c lastc _ (strlit "oh") header_tmp_alloc 32 oh ret Mc Hc Cap1 eq_refl Rc Ec)
as(d & lastd & Rd & Md & Ld & Memd & Gd & Second & Cap2 & Ed).
set(tmp:=heap_next oh(n2w 32)) in *.
assert(Hd:heap_ptr_at d tmp) by(unfold heap_ptr_at;rewrite Gd,FLOOKUP_UPDATE;reflexivity).
destruct(reached_literal_allocation b d lastd _ (strlit "tmp") (Seq byte_command byte_tail) 8 tmp ret Md Hd Cap2 eq_refl Rd Ed)
as(e & laste & Re & Me & Le & Meme & Ge & Third & Cap3 & Ee).
assert(He:has_word e(strlit "h")hp) by(unfold has_word;rewrite Le,Ld,Lc,!FLOOKUP_UPDATE;exact Hb).
assert(Oe:has_word e(strlit "oh")oh) by(unfold has_word;rewrite Le,Ld,!FLOOKUP_UPDATE;reflexivity).
assert(Te:has_word e(strlit "tmp")tmp) by(unfold has_word;rewrite Le,FLOOKUP_UPDATE;reflexivity).
assert(Ke:keccak_scratch_layout e st pad sponge_frontier) by(unfold keccak_scratch_layout;rewrite Ge,Gd,Gc,Gb,!FLOOKUP_UPDATE;exact(conj St(conj Pad Bounds))).
destruct(hash_to_payload_cells e laste ret hp tmp oh st pad sponge_frontier Me He Te Oe Ke Fit ltac:(lia) ltac:(lia) ltac:(pose proof(w2n_lt tmp);lia) Ee)as(pre & last & At & Pay & H & Mem).
assert(Visit:reached payload_header_body s limit_store_tail pre)by(eapply reached_trans;[exact Rb|];eapply reached_trans;[exact Re|exact At]).
exists pre,last;split;[exact Visit|split;[exact Pay|split;[exact H|]]].
assert(W:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory pre a=memory s a).
{ intros a Low End;rewrite(Mem a Low End),Meme,Memd,(Memc a End),Memb;reflexivity. }
split;[|exact W];apply(sponge_block_table_frame s pre hp hp Table (N.le_refl _)).
- exact(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ pre (proj1 M) header_keeps_block_key Visit)).
- rewrite(proj2(path_mapped _ _ _ _ M Visit));symmetry;exact(proj2 M).
- exact W.
Qed.
End Qzb4b.

Module Qzb4c.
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
Import Qzf Qzd Qzb Qz1e Qz83d Qz83f Qz840 Qz7e Qz5cd Qz843 Qz8e Qz99.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qz844 Qz5ca Qzed Qz382 Qz258 Qz171 Qz2c1 Qzc0 Qz96 Qzb0.
Import Qz845.
Import Qz3b0 Qz1d0 Qz641 Qz1d1 Qz1e Qz1e3 Qzc4 Qz8e Qz12c Qz644 Qz1db.
Import Qza17 Qz648 Qzd5 Qz11 Qz428 Qz2bf.
Import Qza19 Qza1a Qz2c0 Qz1a0 Qz9b Qz432.
Import Qza1b Qza1c Qza1d Qza02 Qz45e Qz9af Qz9fa Qz257 Qz2ef.


Import Qz355 Qz9d Qz1df Qz1d5 Qza18 Qz197.

Import asm.
Import Qza21 Qza26 Qza1f Qza27 Qz1d6 Qz1e2 Qz34d Qz9cb Qza28.
Local Opaque guestAst guest_table evaluate.
Definition indexed_transactions:=match header_length_binding with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Definition size_guard:exp 64:=Cmp Lower(panLang.Const(n2w 8388608))(Var Local(strlit "bl")).
Definition reject_size:prog 64:=If size_guard (Raise(strlit "BlockErr")(panLang.Const(n2w 7)))panLang.Skip.
Example header_size_call:header_length_binding=DecCall(strlit "bl")One(strlit "block_rlp_length")[loc "h";loc "pl"](Seq reject_size indexed_transactions).
Proof. reflexivity. Qed.
Lemma size_guard_return {F}(s t:state 64 F) size ret:
has_word s(strlit "bl")size ->evaluate(Seq reject_size indexed_transactions,s)=(Some(panSem.Return ret),t) ->
w2n size<=8388608 /\reached(Seq reject_size indexed_transactions)s indexed_transactions s /\evaluate(indexed_transactions,s)=(Some(panSem.Return ret),t).
Proof.
intros Key E;assert(G:eval s size_guard=Some(ValWord(if 8388608<?w2n size then n2w 1 else n2w 0))).
{ unfold size_guard;cbn[eval];rewrite Key;cbn[ValWord word_cmp];rewrite word_lo_w2n;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(8388608<?w2n size)eqn:High.
- unfold reject_size in E;rewrite(evaluate_eqn(If _ _ _) s)in E;cbn[evaluate_body]in E;rewrite G in E.
change (match evaluate(Raise(strlit "BlockErr")(panLang.Const(n2w 7)),s) with
|(Some _ as r,z)=>(r,z)|(None,z)=>evaluate(indexed_transactions,z)end=(Some(panSem.Return ret),t))in E.
rewrite (evaluate_eqn(Raise _ _)s) in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP(eshapes s)(strlit "BlockErr"));[destruct(_ && _)%bool|];discriminate E.
- assert(R:evaluate(reject_size,s)=(None,s)).
{ unfold reject_size;rewrite(evaluate_eqn(If _ _ _) s);cbn[evaluate_body];rewrite G;change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite R in E;apply N.ltb_ge in High;split;[exact High|split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact R]|exact E]].
Qed.
Theorem older_words_at_indexed_transactions {F}(s t:state 64 F) hp ret:
mapped s ->has_word s(strlit "h")hp ->w2n hp<=w2n heap_limit ->sponge_block_table s hp ->allocated_through(w2n hp)(globals s) ->
evaluate(limit_store_tail,s)=(Some(panSem.Return ret),t) ->
exists u fin size,reached limit_store_tail s indexed_transactions u /\evaluate(indexed_transactions,u)=(Some(panSem.Return ret),fin) /\
has_word u(strlit "bl")size /\w2n size<=8388608 /\allocated_through(w2n hp)(globals u) /\sponge_block_table u hp /\(forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
Proof.
intros M H Hi R Credit E.
destruct(metadata_to_length F s t ret hp M H ltac:(change(w2n hp+248<=18446744073709551616);change(w2n hp<=2952790016)in Hi;lia) Credit E)
as(en & end_ & Site & Body & Hh & (base & Hp & Floor & Fit) & Keep).
pose proof(path_mapped _ _ _ _ M Site)as Me.
assert(Key:keeps_key(strlit "bs")after_init_name limit_store_tail=true)by(vm_compute;reflexivity).
assert(Re:sponge_block_table en hp).
{ apply(sponge_block_table_frame s en hp hp R (N.le_refl _));[exact(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ en (proj1 M) Key Site))|rewrite(proj2 Me),(proj2 M);reflexivity|intros a _ Bound;exact(Keep a Bound)]. }
rewrite header_size_call in Site,Body.
destruct(binding_returns_to_frame _ _ _ _ _ _ _ _ _ _ Site Body)as(vs & p & ls & rt & v & mid & last & Args & L & In & Call & Post & Tail & Exit).
assert(Fn:FLOOKUP guest_table(strlit "block_rlp_length")=Some([(strlit "hdr",One);(strlit "pl",One)],(function_body guestFn_block_rlp_length,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body Args L Call)as Shape.
destruct(shaped_one v Shape)as[size ->].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(block_rlp_length_frame st mid base _ Me Hp Fit Call)as(Ptr & Same)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
assert(K:has_word u(strlit "bl")size)by(unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(size_guard_return u last size ret K Tail)as(Cap & Step & Run).
exists u,last,size;split;[exact(reached_trans _ _ _ _ _ _ Post Step)|split;[exact Run|split;[exact K|split;[exact Cap|split;[exists base;exact(conj Ptr(conj Floor Fit))|]]]]].
split;[|intros a B;change(memory mid a=memory s a);rewrite(Same a ltac:(lia));exact(Keep a B)].
apply(sponge_block_table_frame en u hp hp Re (N.le_refl _)).
- rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ u (proj1 M) Key Post)),(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ s _ en (proj1 M) Key Site));reflexivity.
- change(memaddrs mid=memaddrs en);exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros a _ Bound;apply Same;lia.
Qed.
End Qzb4c.

Module Qzb4d.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qz1d1 Qz1d0.
Definition resumed_slot(key:mlstring)(p:prog 64):=match p with
|Call(Some(Some(Global,_),None)) _ _=>true|_=>framed key p end.
Lemma resumed_slot_sound {F} k p(s t:state 64 F):resumed_slot k p=true ->evaluate(p,s)=(None,t) ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
destruct p;try solve[intros Q E;exact(framed_sound k _ Q _ _ _ E Logic.I)].
destruct o as[[[[scope key]|]handler]|];try destruct scope;try destruct handler;try solve[intros Q E;exact(framed_sound k _ Q _ _ _ E Logic.I)].
intros _ E;rewrite(global_call_locals _ _ _ _ _ E);reflexivity.
Qed.
Fixpoint spine_slot(mark:prog 64->bool)(key:mlstring)(p:prog 64):bool:=
if mark p then true else match p with
|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k))&&spine_slot mark key b
|Seq a b=>resumed_slot key a&&spine_slot mark key b|_=>false end.
Lemma spine_slot_sound {F} mark target(u:state 64 F) p s key:
caller_path mark target u p s ->spine_slot mark key p=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intro Q;[reflexivity| | |].
all:cbn[spine_slot]in Q;rewrite H in Q;apply andb_true_iff in Q as(Keep & Next);rewrite(IHcaller_path Next).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
- eapply resumed_slot_sound;eassumption.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
Qed.
End Qzb4d.

Module Qzb4e.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qz1d1 Qz1d0.
Import Qzb4d Qz3b0.
Definition byte_resumed_slot(key:mlstring)(p:prog 64):=match p with StoreByte _ _=>true|_=>resumed_slot key p end.
Lemma byte_resumed_slot_sound {F} k p(s t:state 64 F):byte_resumed_slot k p=true ->evaluate(p,s)=(None,t) ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
destruct p;try exact(resumed_slot_sound _ _ s t);intros _ E;rewrite(store_byte_locals _ _ _ _ E);reflexivity.
Qed.
Fixpoint byte_spine_slot(mark:prog 64->bool)(key:mlstring)(p:prog 64):bool:=
if mark p then true else match p with
|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(key=k))&&byte_spine_slot mark key b
|Seq a b=>byte_resumed_slot key a&&byte_spine_slot mark key b|_=>false end.
Lemma byte_spine_slot_sound {F} mark target(u:state 64 F) p s key:
caller_path mark target u p s ->byte_spine_slot mark key p=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key.
Proof.
induction 1;intro Q;[reflexivity| | |].
all:cbn[byte_spine_slot]in Q;rewrite H in Q;apply andb_true_iff in Q as(Keep & Next);rewrite(IHcaller_path Next).
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
- eapply byte_resumed_slot_sound;eassumption.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst key;assert(T:bool_decide(k=k)=true)by(apply bool_decide_spec;reflexivity);rewrite T in Keep;discriminate Keep|reflexivity].
Qed.
End Qzb4e.

Module Qzb4f.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qz1a0 Qza1 Qz1e0.
Lemma exact_heap_mark_binding {F}(s t:state 64 F) tail hp ret:
mapped s ->heap_ptr_at s hp ->evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->
exists (b fin:state 64 F),mapped b /\locals b=locals s |+(strlit "mark",ValWord hp) /\memory_globals b=memory_globals s /\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\globals t=globals fin.
Proof.
intros M H E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & pc & ls & sh & val & z & fin & Args & Look & Call & Body & ->).
injection Args as <-;assert(Fn:FLOOKUP guest_table(strlit "heap_mark")=Some([],(function_body guestFn_heap_mark,One))) by(vm_compute;reflexivity).
rewrite(proj1 M) in Look;pose proof(Qz1e0.lookup_body _ _ _ _ _ _ _ _ Fn Look) as ->.
pose proof(mapped_preserved _ _ _ _ Call M) as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z)) in Call.
rewrite evaluate_eqn in Call;cbn [evaluate_body eval set_locals dec_clock set_clock globals] in Call;unfold heap_ptr_at in H;rewrite H in Call.
destruct(_<=?_) in Call;[injection Call as <- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|split;reflexivity].
Qed.
End Qzb4f.

Module Qzb50.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Theorem request_sha_loop {F}(s t:state 64 F) base cat n j:
mapped s ->sha_globals s sha_state_address sha_pad_address ->
has_word s(strlit "arr")base ->has_word s(strlit "cat")cat ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "i")(n2w j) ->
j<=n<=5 ->w2n sponge_frontier<=w2n base ->w2n base+80<=w2n cat ->w2n cat+n*32+8<=w2n heap_limit ->
request_prefix s base n(w2n cat) ->evaluate(request_hash_loop,s)=(None,t) ->
globals t=globals s /\forall a,above_sha_before cat a ->memory t a=memory s a.
Proof.
revert j;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> j M SG Arr Cat Nn I (Le & Small) Low Before Fit Prefix Run.
change(evaluate(While(payload_count_guard "n")hash_descriptor_row,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s(payload_count_guard "n"))as[[[w]| |]|]eqn:Guard;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as <-;split;[reflexivity|intros a _;reflexivity]].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(payload_guard_bound s "n" j n w Le ltac:(change(2^32)with 4294967296;lia) I Nn Guard Nz)as Less.
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(hash_descriptor_row,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(byte_flow_sound hash_descriptor_row eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(request_sha_row (dec_clock s) z base cat n j M SG Arr Cat I ltac:(lia) Fit Prefix Step)as(G & W).
assert(SGz:sha_globals z sha_state_address sha_pad_address)by(unfold sha_globals;rewrite G;exact SG).
assert(Nz':has_word z(strlit "n")(n2w n))by(unfold has_word;rewrite(framed_sound(strlit "n")hash_descriptor_row eq_refl _ _ _ Step Logic.I);exact Nn).
assert(Az:has_word z(strlit "arr")base)by(unfold has_word;rewrite(framed_sound(strlit "arr")hash_descriptor_row eq_refl _ _ _ Step Logic.I);exact Arr).
assert(Cz:has_word z(strlit "cat")cat)by(unfold has_word;rewrite(framed_sound(strlit "cat")hash_descriptor_row eq_refl _ _ _ Step Logic.I);exact Cat).
pose proof(counter_effect_sound(strlit "i")hash_descriptor_row 1 eq_refl(dec_clock s)(n2w j) I)as Iz.
rewrite Step in Iz;change(has_word z(strlit "i")(n2w j+n2w 1)%w)in Iz;rewrite word_add_n2w in Iz.
assert(Pz:request_prefix z base n(w2n cat)).
{ intros k K;destruct(Prefix k K)as(buf & size & Lo & One & B & A & D).
assert(Safe:w2n base+n*16<dimword 64)by(change(w2n heap_limit)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
destruct(withdrawal_slot_position base n k K Safe)as(P & Q).
exists buf,size;split;[exact Lo|split;[exact One|split;[exact B|]]].
split;rewrite W by(unfold above_sha_before;lia);assumption. }
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH (clock z)ltac:(lia) z eq_refl (j+1)(mapped_preserved _ _ _ _ Step M)SGz Az Cz Nz' Iz ltac:(lia) Low Before Fit Pz Run)as(Gt & Wt).
split;[exact(eq_trans Gt G)|intros a Region;exact(eq_trans(Wt a Region)(W a Region))].
Qed.
End Qzb50.

Module Qzb51.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb50 Qz506 Qzc7.
Definition concat_len:exp 64:=Panop Mul [loc "n";Const(n2w 32)].
Definition concat_finish:prog 64:=Seq(discard "sha256"[loc "cat";concat_len;loc "out"])
(Seq(discard "heap_release"[loc "mark"])(panLang.Return(Const(n2w 0)))).
Lemma concat_length {F}(s:state 64 F)n:
has_word s(strlit "n")(n2w n) ->eval s concat_len=Some(ValWord(n2w(n*32))).
Proof. intro H;unfold concat_len;cbn[loc eval OPT_MMAP];rewrite H;change(Some(@ValWord 64(n2w n*n2w 32)%w)=Some(ValWord(n2w(n*32))));rewrite word_mul_n2w;reflexivity. Qed.
Theorem request_sha_finish_outside {F}(s t:state 64 F) mark n out floor ret:
mapped s ->sha_globals s sha_state_address sha_pad_address ->n<=5 ->has_word s(strlit "n")(n2w n) ->
has_word s(strlit "mark")mark ->has_word s(strlit "out")out ->w2n out+32<=dimword 64 ->
evaluate(concat_finish,s)=(Some(panSem.Return ret),t) ->
globals t=globals s |+(strlit "heap_ptr",ValWord mark) /\forall a,above_sha_before floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG Small Nn Mk Dst Fit E;unfold concat_finish in E.
Ltac take_call E u Call Tail:=lazymatch type of E with evaluate(Seq ?p _,_)=_=>
destruct(seq_return_after p _ _ _ _ (fun x y v X=>byte_flow_sound p eq_refl x y _ X) E)as(u & Call & Tail)end.
take_call E u Sha Tail;take_call Tail z Release End.
assert(Len:forall v,eval s concat_len=Some v ->exists k,v=ValWord(n2w k) /\k+64<dimword 64).
{ intros v H;rewrite(concat_length s n Nn)in H;injection H as <-;exists(n*32);split;[reflexivity|change(dimword 64)with 18446744073709551616;lia]. }
destruct(sha_discard_outside s u (loc "cat") concat_len (loc "out") out floor M SG Len Dst Fit Sha)as(G & Frame).
assert(Mu:has_word u(strlit "mark")mark)by(unfold has_word;rewrite(framed_sound(strlit "mark")(discard "sha256"[loc "cat";concat_len;loc "out"]) eq_refl _ _ _ Sha Logic.I);exact Mk).
destruct(release_mark_effect u z mark (proj1(mapped_preserved _ _ _ _ Sha M)) Mu Release)as(_ & Mem & Gl).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
change(globals z=globals s |+(strlit "heap_ptr",ValWord mark) /\forall a,above_sha_before floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory z a=memory s a);rewrite Gl,G,Mem;auto.
Qed.
End Qzb51.

Module Qzb52.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb4f Qzb39 Qzb50 Qzb51 Qz1a0 Qz99 Qza1 Qzc7 Qz197.
Definition concat_alloc:exp 64:=Op asm.Add[concat_len;Const(n2w 8)].
Definition concat_body:prog 64:=Dec(strlit "i")One(Const(n2w 0))(Seq request_hash_loop concat_finish).
Theorem request_hash_outside {F}(s t:state 64 F) base hp n out floor ret:
mapped s ->sha_globals s sha_state_address sha_pad_address ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "arr")base ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "out")out ->
n<=5 ->w2n sponge_frontier<=w2n base ->w2n base+80<=w2n hp ->w2n floor<=w2n hp ->w2n out+32<=dimword 64 ->
request_prefix s base n(w2n hp) ->evaluate(function_body guestFn_compute_requests_hash,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,above_sha_before floor a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros M SG H Cap Arr Nn Dst Small Low Before Floor Fit Prefix E.
change(evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall(strlit "cat")One(strlit "alloc")[concat_alloc]concat_body),s)=(Some(panSem.Return ret),t))in E.
destruct(exact_heap_mark_binding _ _ _ _ _ M H E)as(b & fin & Mb & Lb & Data & Alloc & Mt & Gt).
unfold memory_globals in Data;injection Data as MemB Gb.
Ltac local_after name L := unfold has_word;rewrite L,FLOOKUP_UPDATE;destruct(decide _)as[|];first[reflexivity|assumption|congruence|exfalso;congruence].
assert(Nb:has_word b(strlit "n")(n2w n))by(local_after "n" Lb).
assert(Sz:eval b concat_alloc=Some(ValWord(n2w(n*32+8)))).
{ unfold concat_alloc;cbn[eval OPT_MMAP];rewrite(concat_length b n Nb);change(Some(@ValWord 64(n2w(n*32)+n2w 8)%w)=Some(ValWord(n2w(n*32+8))));rewrite word_add_n2w;reflexivity. }
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;rewrite Gb;exact H).
destruct(exact_allocate_binding b fin (strlit "cat") concat_alloc concat_body (n*32+8) hp ret Mb Hb Cap ltac:(change(dimword 64)with 18446744073709551616;lia) Sz Alloc)
as(c & last & Mc & Lc & MemC & Hc & Room & Limit & Phase & Mf & Gf & Gc).
destruct(returned_decl _ _ _ _ _ _ _ Phase)as(x & endst & V & Run & ->);injection V as <-.
set(head:=set_var(strlit "i")(ValWord(n2w 0))c)in *.
destruct(seq_return_after request_hash_loop concat_finish head endst ret (fun a z v X=>byte_flow_sound request_hash_loop eq_refl a z _ X) Run)as(u & Loop & Finish).
Ltac local_c lc lb := unfold has_word in *;rewrite lc,FLOOKUP_UPDATE;destruct(decide _);[congruence|];rewrite lb,FLOOKUP_UPDATE;destruct(decide _);congruence.
assert(Ac:has_word c(strlit "arr")base)by(local_c Lc Lb).
assert(Nc:has_word c(strlit "n")(n2w n))by(local_c Lc Lb).
assert(Oc:has_word c(strlit "out")out)by(local_c Lc Lb).
assert(Kc:has_word c(strlit "mark")hp)by(local_c Lc Lb).
assert(Cc:has_word c(strlit "cat")hp)by(local_after "cat" Lc).
assert(SGc:sha_globals head sha_state_address sha_pad_address).
{ change(sha_globals c sha_state_address sha_pad_address);unfold sha_globals;rewrite Gc,Gb;destruct SG as(S1 & S2);split;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Pc:request_prefix head base n(w2n hp))by(change(request_prefix c base n(w2n hp));unfold request_prefix;rewrite MemC,MemB;exact Prefix).
Ltac inherit_local := apply bind_other;[discriminate|assumption].
destruct(request_sha_loop head u base hp n 0 Mc SGc ltac:(inherit_local) ltac:(inherit_local) ltac:(inherit_local) ltac:(apply bind_same) ltac:(lia) Low Before ltac:(lia) Pc Loop)as(Gu & Wu).
assert(SGu:sha_globals u sha_state_address sha_pad_address)by(unfold sha_globals;rewrite Gu;exact SGc).
Ltac after_loop key loopE := unfold has_word;rewrite(framed_sound(strlit key)request_hash_loop eq_refl _ _ _ loopE Logic.I);apply bind_other;[discriminate|assumption].
destruct(request_sha_finish_outside u endst hp n out floor ret (mapped_preserved _ _ _ _ Loop Mc) SGu Small ltac:(after_loop "n" Loop) ltac:(after_loop "mark" Loop) ltac:(after_loop "out" Loop) Fit Finish)as(Ge & We).
change(globals fin=globals endst)in Gf;change(memory fin=memory endst)in Mf.
change(globals u=globals c)in Gu.
split.
- rewrite Gt,Gf,Ge,Gu,Gc,Gb,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;symmetry;exact H|reflexivity].
- intros a Reg Apart;rewrite Mt,Mf,We by assumption;rewrite Wu by(unfold above_sha_before in *;lia);change(memory c a=memory s a);rewrite MemC,MemB;reflexivity.
Qed.
Theorem request_hash_frame {F}(s t:state 64 F) base hp n out floor ret:
mapped s ->sha_globals s sha_state_address sha_pad_address ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "arr")base ->has_word s(strlit "n")(n2w n) ->has_word s(strlit "out")out ->
n<=5 ->w2n sponge_frontier<=w2n base ->w2n base+80<=w2n hp ->w2n floor<=w2n hp ->w2n floor<=w2n out ->w2n out+32<=dimword 64 ->
request_prefix s base n(w2n hp) ->evaluate(function_body guestFn_compute_requests_hash,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,above_sha_before floor a ->memory t a=memory s a.
Proof.
intros M SG H Cap Arr Nn Dst Small Low Before Floor Dlow Fit Prefix E;destruct(request_hash_outside s t base hp n out floor ret M SG H Cap Arr Nn Dst Small Low Before Floor Fit Prefix E)as(G & W).
split;[exact G|intros a R;apply W;[exact R|left;unfold above_sha_before in R;lia]].
Qed.
End Qzb52.

Module Qzb53.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import list.
Import Qzb52 Qza02 Qz1a0 Qz99 Qzc7.
Definition header_request_args:list(exp 64):=[RField 0(loc "reqs");RField 1(loc "reqs");loc "rh"].
Theorem header_request_hash_call {F}(s t:state 64 F) base hp n dst hdr:
mapped s ->sha_globals s sha_state_address sha_pad_address ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(locals s)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) ->has_word s(strlit "rh")dst ->
n<=5 ->w2n hdr<=w2n base ->w2n base+80<=w2n hp ->w2n hdr<=w2n dst ->w2n dst+32<=dimword 64 ->
request_prefix s base n(w2n hp) ->sponge_block_table s hdr ->
evaluate(discard "compute_requests_hash" header_request_args,s)=(None,t) ->globals t=globals s /\sponge_block_table t hdr.
Proof.
intros M SG H Cap Reqs Dest Small Low Room Floor Fit Prefix Table E.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
unfold header_request_args,loc in Args;cbn[OPT_MMAP eval]in Args;rewrite Reqs,Dest in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "compute_requests_hash")=Some([(strlit "arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_compute_requests_hash,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Before:w2n sponge_frontier<=w2n base)by(destruct Table as(bs & tab & _ & _ & A & B & C & _);lia).
Ltac param st := unfold st,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
destruct(request_hash_frame entry z base hp n dst hdr rv M SG H Cap ltac:(param entry) ltac:(param entry) ltac:(param entry)
Small Before Room ltac:(lia) Floor Fit Prefix Run)as(G & W).
split;[exact G|apply(sponge_block_table_frame entry z hdr hdr Table(N.le_refl _));[rewrite G;reflexivity|exact(proj1(evaluate_invariants _ _ _ _ Run))|intros a A B;apply W;split;assumption]].
Qed.
End Qzb53.

Module Qzb54.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f5.
Theorem root_setup_preserves_older {F}(s t:state 64 F)fr node hp:
code s=guest_table ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
w2n hp<=w2n fr ->w2n fr+48<=dimword 64 ->evaluate(root_setup,s)=(None,t) ->
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros C Fr Node Hp Fit Low End Run.
destruct(seq_done _ _ _ _ Run) as (x & A & R1).
destruct(seq_done _ _ _ _ R1) as (y & B & R2).
destruct(seq_done _ _ _ _ R2) as (u & D & Call).
destruct(header_store s x _ fr 0 (panLang.Const(n2w 0)) (n2w 0) Fr eq_refl A) as (Lx & Gx & Mx).
assert(Fx:has_word x(strlit "fr")fr) by(unfold has_word;rewrite Lx;exact Fr).
assert(Nx:has_word x(strlit "node")node) by(unfold has_word;rewrite Lx;exact Node).
destruct(header_store x y _ fr 8 (Var Local(strlit "node")) node Fx Nx B) as (Ly & Gy & My).
assert(Fy:has_word y(strlit "fr")fr) by(unfold has_word;rewrite Ly,Lx;exact Fr).
destruct(header_store y u _ fr 16 (panLang.Const(n2w 0)) (n2w 0) Fy eq_refl D) as (Lu & Gu & Mu).
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as (vs & p & ls & sh & ret & z & Args & Look & Exec & _ & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Lu,Ly,Lx,Fr,Node in Args;injection Args as <-.
assert(Cu:code u=guest_table) by(rewrite(evaluate_code_invariant _ _ _ _ D),(evaluate_code_invariant _ _ _ _ B),(evaluate_code_invariant _ _ _ _ A);exact C).
change(lookup_code(code u)(strlit "_node_rlp_begin")[ValWord fr;ValWord node]=Some(p,(ls,sh))) in Look.
unfold lookup_code in Look;rewrite Cu,begin_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(FE:has_word entry(strlit "fr")fr) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(HE:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)) by(change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gu,Gy,Gx;exact Hp).
pose proof(begin_preserves_separated entry z hp fr ret Cu HE Fit FE Exec) as Rest.
intros a Small.
assert(Sep:forall off,off<=40 ->a<>(fr+n2w off)%w)by(intros off Bound Eq;subst a;rewrite frame_slot_offset in Small by lia;lia).
change(memory z a=memory s a);rewrite Rest by(first[left;exact Small|apply Sep;lia]).
change(memory u a=memory s a);rewrite Mu,My,Mx;repeat destruct(decide _);first[reflexivity|exfalso;apply(Sep 0 ltac:(lia));congruence|exfalso;apply(Sep 8 ltac:(lia));congruence|exfalso;apply(Sep 16 ltac:(lia));congruence].
Qed.
End Qzb54.

Module Qzb55.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f5.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qzaf Qz3f6 Qz72e Qz432 Qzed Qz1e Qz1d0 Qzb54 Qz754 Qz3f8 Qz337 Qz5cd Qz2c1 Qz3d4.
Definition fill_encoding_loop:=match fill_loop_tail with Seq p _=>p|_=>panLang.Skip end.
Theorem root_body_walk_frame {F}(s t:state 64 F)fr node hp ret:
code s=guest_table ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
evaluate(root_body,s)=(Some(panSem.Return ret),t) ->
exists entry post,reached root_body s fill_encoding_loop entry /\evaluate(fill_encoding_loop,entry)=(None,post) /\packed_walk entry fr[fr] /\
memory entry(fr+n2w 8)%w=Word node /\(forall a,w2n a+8<=w2n hp ->memory entry a=memory s a) /\memory t=memory post /\(mapped s ->guest_arenas s ->guest_arenas entry /\allocated_through(w2n hp)(globals entry)).
Proof.
intros C Fr Node Sp Hp Fit Low Room Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (x & A & R1).
destruct(return_after_store _ _ _ _ _ _ R1) as (y & B & R2).
destruct(return_after_store _ _ _ _ _ _ R2) as (u & D & R3).
lazymatch type of R3 with evaluate(Seq ?p _,_)=_ =>
destruct(seq_return_after p _ _ _ _ (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) R3) as (z & Call & Rest) end.
assert(Setup:evaluate(root_setup,s)=(None,z)).
{ eapply normal_sequence;[exact A|eapply normal_sequence;[exact B|eapply normal_sequence;[exact D|exact Call]]]. }
destruct(packed_root_entry _ _ _ _ _ C Fr Node Sp Hp Fit Low Room Setup) as (Stack & Child & LocalFr).
lazymatch type of Rest with evaluate(?decl,_)=_=>assert(Site:reached root_body s decl z)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact A]|apply seq_right_run;exact B]|apply seq_right_run;exact D]|apply seq_right_run;exact Call])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Rest)as(v & last & Read & _ & Hit & Body & ->).
change(FLOOKUP(locals z)(strlit "fr")=Some v)in Read;rewrite LocalFr in Read;injection Read as <-.
set(head:=set_var top_key(ValWord fr)z)in *.
change(evaluate(Seq fill_encoding_loop (Seq(release_call(strlit "scratch_release")(Var Local(strlit "mark")))(panLang.Return(panLang.Const(n2w 0)))),head)=(Some(panSem.Return ret),last))in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(fill_encoding_loop,head))as[[r|]post]eqn:Walk.
{ injection Body as -> _;pose proof(byte_flow_sound fill_encoding_loop eq_refl _ _ _ Walk)as Bad;contradiction. }
destruct(returning_sequence (release_call(strlit "scratch_release")(Var Local(strlit "mark"))) _ post last ret eq_refl Body)as(fin & Release & End).
assert(Cp:code post=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Walk);change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Setup);exact C).
destruct(release_call_effect _ _ _ post fin scratch_release_decl Cp Release)as(mark & _ & _ & Mem & _).
destruct(encoding_return fin last (panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
exists head,post;split;[eapply reached_child;[exact Hit|apply seq_left_run]|split;[exact Walk|split;[exact Stack|split;[exact Child|split;[|split;[exact Mem|]]]]]].
- exact(root_setup_preserves_older s z fr node hp C Fr Node Hp Fit ltac:(change(2952790016<=w2n fr)in Low;change(w2n hp<=2952790016)in Fit;lia) ltac:(pose proof(w2n_lt hp);unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia) Setup).
- intros Map Arena;split;[exact(root_setup_keeps_arenas s z None Map Arena Setup Logic.I)|].
destruct(walk_heap_monotone root_setup s z hp None (proj2 walk_arenas_checked) Map Hp Fit Setup Logic.I)as(next & Ptr & Limits);exists next;exact(conj Ptr Limits).
Qed.
End Qzb55.

Module Qzb56.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f5.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qz1d0 Qzb54 Qz754 Qz3f8 Qz337 Qz5cd Qz2c1 Qz3d4.
Import Qz3f6 Qz25d Qz432 Qz1e Qz1e3 Qzb55 Qzaf Qz61d Qz15 Qz1a0.
Theorem returning_fill_walk_from {F}(origin:prog 64)(start s t:state 64 F)node hp ret:
mapped s ->guest_arenas s ->heap_ptr_at s hp ->has_word s(strlit "node")node ->
reached origin start(function_body guestFn__node_rlp_fill)s ->
evaluate(function_body guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
exists fr head post,reached origin start fill_encoding_loop head /\evaluate(fill_encoding_loop,head)=(None,post) /\
packed_walk head fr[fr] /\memory head(fr+n2w 8)%w=Word node /\
(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) /\memory t=memory post /\guest_arenas head /\allocated_through(w2n hp)(globals head).
Proof.
intros M Arena;pose proof(proj1 M)as C;pose proof Arena as (orig & fp & sp & (Hp & Fp & Sp) & _ & Fit & Low & Order & High & _);intros H Node At E.
unfold heap_ptr_at in H;rewrite H in Hp;injection Hp as <-.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & p & ls & sh & rv & u & fin & [= <-] & L & _ & Mark & _ & Site & Tail & ->).
rewrite C in L;destruct(mark_result _ _ _ s u sp rv L Sp Mark)as[-> ->].
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs & pc & locals0 & rt & v & z & fin' & [= <-] & Look & _ & Alloc & _ & Init & Run & ->).
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code s) in Look;rewrite C,scratch_lookup_sized in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dom.
lazymatch type of Alloc with evaluate(_,?st)=_=>assert(Az:guest_arenas z)by(exact(scratch_preserves_arenas st z (n2w 48) v Arena C eq_refl Alloc))end.
apply(scratch_sized_return (n2w 48) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p0 & low & Gp & Gf & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0)) in Gp;rewrite Sp in Gp;injection Gp as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in Gf;rewrite Fp in Gf;injection Gf as <-.
set(q:=scratch_base(n2w 48)sp) in *;specialize(Room Order);change(w2n q+48<=w2n sp) in Room.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Q:has_word entry(strlit "fr")q /\has_word entry(strlit "node")node).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(S:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact H. }
destruct(root_body_walk_frame entry fin' q node hp ret (eq_trans Cz C)(proj1 Q)(proj2 Q) S H0 Fit ltac:(lia) ltac:(lia) Run)
as(head & post & Hit & Walk & Packed & Child & Older & Exit & Layout).
assert(Me:mapped entry)by(split;[exact(eq_trans Cz C)|exact(eq_trans Dom(proj2 M))]).
exists q,head,post;split;[exact(reached_trans _ _ _ _ _ _ Init Hit)|split;[exact Walk|split;[exact Packed|split;[exact Child|split;[|split;[exact Exit|exact(Layout Me Az)]]]]]].
intros a Small;rewrite Older by exact Small;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qzb56.

Module Qzb57.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz41a Qz3f3 Qzaf.

Import Qz481 Qz1d0 Qz45e Qz41d Qz3c6 Qz9d.
Definition encoding_table_word floor (a:word 64):=w2n sponge_frontier<=w2n a /\w2n a+8<=floor.
Theorem scan_decision_older_words {F} (s u t:state 64 F) hp fp sp q rest (floor:N):
floor<=w2n hp ->code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
packed_walk s sp(q::rest) ->has_word s(strlit "child")(n2w 0) ->
evaluate(scan_choices,s)=(None,u) ->
(reached (If fill_decision fill_push_arm fill_pop_arm) u fill_pop_arm u ->evaluate(fill_pop_arm,u)=(None,t) ->forall mid,evaluate(fill_finish_call,u)=(None,mid) ->forall p,In p(q::rest) \/ encoding_table_word floor p ->memory mid p=memory u p) ->
evaluate(If fill_decision fill_push_arm fill_pop_arm,u)=(None,t) ->
exists next after,packed_walk t next after /\push_or_pop sp next (q::rest) after /\forall a,encoding_table_word floor a ->memory t a=memory s a.
Proof.
intros Floor C (Hp & Fp & Sp) (_ & Fit & Low & Order & High & _) Stack Init Scan Protect Choice.
pose proof(packed_scan s u sp q rest C Stack Scan) as Packed.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Scan) C) as Cu.
assert(ScanMem:forall a,w2n a+8<=floor ->memory u a=memory s a).
{ destruct Stack as(_ & Lsp & Top & Links).
destruct Links as(Base & Nz & Link & Tail).
pose proof(packed_rlp_space _ _ _ Tail)as Room.
assert(FitQ:w2n q+48<=dimword 64)by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
intros a Small;apply(scan_frame_cell s u q a C Top);[intro Eq;subst a;rewrite frame_slot_offset in Small by lia;change(2952790016<=w2n sp)in Lsp;change(w2n hp<=2952790016)in Fit;lia|exact Scan]. }
destruct(normal_branch_reach _ _ _ _ _ _ _ (reached_root _ _) Choice)as[(_ & Push)|(Hit & Pop)].
- destruct(surviving_scalar s u scan_choices _ _ eq_refl Init Scan) as (node & Child).
assert(Keep:forall key,In key [strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key K;exact(full_globals_sound _ _ (preserves_key_sound _ 4) scan_choices (scan_preserves_pointer key K) s u None C Scan). }
destruct Packed as (Su & _ & Top & Links).
destruct(packed_child_push u t sp fp hp node (q::rest) Cu Su ltac:(rewrite Keep by(cbn;auto);exact Fp)
ltac:(unfold scratchStart in Low;lia) Top Links Child ltac:(rewrite Keep by(cbn;auto);exact Hp) Fit Low Push)
as (new & Above & Drop & _ & New & _ & Writes).
exists new,(new::q::rest);split;[exact New|split;[left;exists new;auto|intros a [_ Small];rewrite Writes by(left;lia);exact(ScanMem a Small)]].
- specialize(Protect Hit Pop);exists sp,rest;destruct(packed_pop_result u t sp q rest Cu Packed ltac:(intros mid Done a In;apply(Protect mid Done a);left;exact In) Pop)as(StackT & Move).
split;[exact StackT|split;[exact Move|]].
destruct(seq_done _ _ _ _ Pop)as(mid & Done & Step);destruct(assignment_state _ _ _ _ Step)as(v & _ & ->).
intros a Small;change(memory mid a=memory s a);rewrite(Protect mid Done a(or_intror Small));apply ScanMem;exact(proj2 Small).
Qed.
End Qzb57.

Module Qzb58.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz41d Qz41a Qz3f3 Qzaf.
Import Qz41e Qzb57 Qz432.
Definition finish_frame_words {F} root(start:state 64 F) floor:=forall u sp q rest,
reached root start walk_choice u ->packed_walk u sp(q::rest) ->forall popped,reached walk_choice u fill_pop_arm u ->evaluate(fill_pop_arm,u)=(None,popped) ->forall mid,evaluate(fill_finish_call,u)=(None,mid) ->
forall p,In p(q::rest) \/encoding_table_word floor p ->memory mid p=memory u p.
Theorem encoding_row_older_words {F} root (start s t:state 64 F) sp q rest floor:
reached root start rlp_walk s ->code s=guest_table ->guest_arenas s ->packed_walk s sp (q::rest) ->
allocated_through floor(globals s) ->finish_frame_words root start floor ->evaluate(rlp_walk,s)=(None,t) ->
exists next after,packed_walk t next after /\push_or_pop sp next (q::rest) after /\forall a,encoding_table_word floor a ->memory t a=memory s a.
Proof.
intros Here C (hp & fp & ptr & (Hp & Fp & Sp) & Ordered) Packed (heap & Gp & Lower & Cap) Protect Run;rewrite Hp in Gp;injection Gp as <-.
destruct Packed as (G & Low & Top & Links);rewrite G in Sp;injection Sp as <-.
destruct(normal_decl _ _ _ _ _ _ Run) as (nd & a & Read & A & ->).
destruct(scalar_load_word _ _ _ Read) as (node & ->).
destruct(normal_decl _ _ _ _ _ _ A) as (kind & b & Tag & B & ->).
destruct(scalar_load_word _ _ _ Tag) as (k & ->).
destruct(normal_decl _ _ _ _ _ _ B) as (child & c & [= <-] & D & ->).
destruct(normal_decl _ _ _ _ _ _ D) as (found & last & [= <-] & E & ->).
destruct(seq_done _ _ _ _ E) as (mid & Scan & Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(K:has_word entry top_key q /\has_word entry(strlit "child")(n2w 0)).
{ unfold entry,top_key,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:packed_walk entry sp(q::rest)) by(exact(conj G(conj Low(conj(proj1 K) Links)))).
assert(Site:reached root start walk_choice mid).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ Scan)].
unfold entry.
lazymatch type of A with evaluate(?p,_) = _ => pose proof(reached_child _ _ _ _ _ _ Here
(dec_run (strlit "nd") One _ p s _ Read eq_refl)) as H1 end.
lazymatch type of B with evaluate(?p,_) = _ => pose proof(reached_child _ _ _ _ _ _ H1
(dec_run (strlit "k") One _ p _ _ Tag eq_refl)) as H2 end.
lazymatch type of D with evaluate(?p,_) = _ => pose proof(reached_child _ _ _ _ _ _ H2
(dec_run (strlit "child") One (panLang.Const(n2w 0)) p _ (ValWord(n2w 0)) eq_refl eq_refl)) as H3 end.
eapply reached_child;[exact H3|apply dec_run;reflexivity]. }
pose proof(packed_scan entry mid sp q rest C Initial Scan) as Mid.
destruct(scan_decision_older_words entry mid last hp fp sp q rest floor Lower C (conj Hp(conj Fp G)) Ordered Initial
(proj2 K) Scan (Protect mid sp q rest Site Mid last) Choice) as (next & after & Final & Move & Older).
exists next,after;split;[repeat (apply packed_leave;[discriminate|]);exact Final|exact(conj Move Older)].
Qed.
End Qzb58.

Module Qzb59.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz41d Qz41a Qz3f3 Qzaf.
Import Qz41e Qzb57.
Import Qzb58 Qzb55 Qz3f6 Qz72e Qz5cd Qz382 Qz432.
Import panProps.
Theorem returning_encoding_loop {F} root(start s t:state 64 F)floor sp frames:
reached root start fill_encoding_loop s ->mapped s ->guest_arenas s ->allocated_through floor(globals s) ->packed_walk s sp frames ->
finish_frame_words root start floor ->evaluate(fill_encoding_loop,s)=(None,t) ->forall a,encoding_table_word floor a ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t sp frames Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames Same At M Arena Floor Packed Finish E.
change(evaluate(While(Cmp asm.NotEqual(Var Local top_key)(panLang.Const(n2w 0)))rlp_walk,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E end.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|injection E as <-;auto].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
assert(Row:reached root start rlp_walk(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;eassumption]).
destruct(evaluate(rlp_walk,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(byte_flow_sound rlp_walk eq_refl _ _ _ Run)as Bad;destruct r;contradiction || discriminate E. }
destruct frames as[|q rest].
{ destruct Packed as(_ & _ & Top & _);cbn[eval]in G;rewrite Top in G;injection G as <-;contradiction Nz;reflexivity. }
destruct(encoding_row_older_words root start (dec_clock s) u sp q rest floor Row (proj1 M) Arena Packed Floor Finish Run)as(next & after & Live & Move & Old).
assert(U:mapped u)by(exact(mapped_preserved _ (dec_clock s) _ _ Run M)).
assert(Au:guest_arenas u)by(exact(walk_keeps_arenas (dec_clock s) u None M Arena Run Logic.I)).
assert(Fu:allocated_through floor(globals u))by(exact(credit_check_sound _ (unrelated_heap_floor floor) _ (walk_helper_floor floor) rlp_walk (proj1 walk_arenas_checked)(dec_clock s)u None M Floor Run Logic.I)).
assert(Next:reached root start fill_encoding_loop u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|exact Nz|exact Tick|exact Run|left;reflexivity]]).
assert(Short:clock u<fuel)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in *;lia).
intros a Bound;rewrite(IH (clock u) Short u t next after eq_refl Next U Au Fu Live Finish E a Bound);apply Old;exact Bound.
Qed.
End Qzb59.

Module Qzb5a.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qz1a0 Qzb0 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46 Qz61d.
Import Qz423 Qz2c0 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e Qz923.
Import Qza4f Qz72e Qz3f6 Qz463 Qz382 Qz1e2 ProtectedGlobal Qz258.
Definition fill_floor_calls f:=walk_helpers f ||bool_decide(f=strlit "scratch_mark" \/ f=strlit "scratch_release").
Lemma fill_floor_checked:arena_check fill_floor_calls(function_body guestFn__node_rlp_fill)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma fill_floor_sound {F} low:@credit_env(allocated_through low) F fill_floor_calls.
Proof.
intros f Checked;unfold fill_floor_calls in Checked;apply Bool.orb_true_iff in Checked;destruct Checked as[Walk|Scratch];[exact(walk_helper_floor low f Walk)|].
apply bool_decide_spec in Scratch;destruct Scratch as[->| ->];intros vs pc ls rt L s t value M (hp & Hp & B) Run;
exists hp;split;[|exact B| |exact B].
- assert(Fn:FLOOKUP guest_table(strlit "scratch_mark")=Some([],(function_body guestFn_scratch_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "heap_ptr") 1)(function_body guestFn_scratch_mark)eq_refl (set_locals ls s)t _ (proj1 M) Run);exact Hp.
- assert(Fn:FLOOKUP guest_table(strlit "scratch_release")=Some([(strlit "m",One)],(function_body guestFn_scratch_release,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "heap_ptr") 1)(function_body guestFn_scratch_release)eq_refl (set_locals ls s)t _ (proj1 M) Run);exact Hp.
Qed.
Theorem fill_layout_from_table {F}(s t:state 64 F)hdr ret:
mapped s ->root_encoding_layout s hdr ->evaluate(function_body guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
sponge_block_table t hdr ->root_encoding_layout t hdr.
Proof.
intros M (hp & Hp & Low & Fit & (St & Pad & A & P & H & H2) & T) E Tab.
assert(Floor:allocated_through(w2n hdr)(globals s))by(exists hp;auto).
destruct(credit_check_sound _ (unrelated_heap_floor _) _ (fill_floor_sound _) _ fill_floor_checked s t _ M Floor E Logic.I)as(next & Next & L & Bound).
exists next;split;[exact Next|split;[exact L|split;[exact Bound|split;[|exact Tab]]]].
split;[|split;[|auto]].
- rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "keccak_st") 12)(function_body guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity) s t _ (proj1 M) E);exact St.
- rewrite(full_globals_sound _ _ (preserves_key_sound (strlit "keccak_pad") 12)(function_body guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity) s t _ (proj1 M) E);exact Pad.
Qed.
End Qzb5a.

Module Qzb5b.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qz936 Qz8e9.
Import Qz729 Qz435 Qz42f Qz44f Qzb57.
Lemma pool_digest_child {F}(s:state 64 F)live kinds node child:
holds(trie_graph_assertion kinds live)(memory s) ->live node ->child<>n2w 0 ->finish_child_slot(memory s)node child ->live child.
Proof.
intros G In Nz [[T C]|(T & i & Bound & C)];destruct(G node In)as(Tag & Edges);rewrite T in Tag;destruct(kinds node);try discriminate Tag.
- cbn[stored_edges]in Edges;rewrite C in Edges;destruct Edges;[contradiction|assumption].
- specialize(Edges i Bound);unfold slot_at in Edges;rewrite C in Edges;destruct Edges;[contradiction|assumption].
Qed.
Theorem pool_finish_permission {F}(s:state 64 F)h hp (hdr:word 64) live kinds node a value:
split_path_pool s h hp live kinds ->live node ->w2n hdr<=w2n h ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
(encoding_table_word(w2n hdr)a \/w2n heap_limit<=w2n a) ->
caller_finish_permission s node(word_points_to a value).
Proof.
intros(o & d & sec & Heap & _ & _ & Floor & _ & _ & High & _ & Blocks & Graph & _) In Low Fit (St & Pad & Al & Ap & Rs & Rp) Region.
assert(Above:w2n sponge_frontier<=w2n a)by(destruct Region as[[A B]|A];[exact A|change(2701132496<=w2n a);change(2952790016<=w2n a)in A;lia]).
assert(Away:forall n,live n ->forall off,off<=24 ->a<>(n+n2w off)%w).
{ intros n Member off Small Eq;destruct Blocks as(Bounds & _);specialize(Bounds n Member);specialize(High n Member).
assert(Room:w2n n+32<=w2n hp)by(destruct(kinds n);cbn in Bounds;lia).
unfold encoding_table_word in Region;subst a;rewrite frame_slot_offset in Region by(pose proof(w2n_lt hp);lia).
destruct Region as[[_ Gap]|Gap];lia. }
split;[|split;[intro Eq;apply(Away node In 8 ltac:(lia));symmetry;exact Eq|split;[intro Eq;apply(Away node In 16 ltac:(lia));symmetry;exact Eq|split]]].
- intros b P;rewrite Heap in P;injection P as <-;intros x Eq;change(x=a)in Eq;subst x;destruct Region as[[_ H]|H];[left;lia|right;exact H].
- intros _ st pad S P;rewrite St in S;injection S as <-;rewrite Pad in P;injection P as <-.
split;intros x Eq Over;change(x=a)in Eq;subst x;unfold overlaps_bytes in Over;lia.
- intros child C (Nz & _);intro Eq;apply(Away child (pool_digest_child s live kinds node child Graph In Nz C) 24 ltac:(lia));symmetry;exact Eq.
Qed.
End Qzb5b.

Module Qzb5c.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qz936 Qz8e9.
Import Qz729 Qz435 Qz42f Qz44f Qzb57.
Import Qzb5b Qzc7 Qz506 Qz3f0 Qz41e Qz41a Qz452 Qz1a0.
Lemma packed_links_above m low frames:packed_rlp_links m low frames ->forall p,In p frames ->low<=w2n p.
Proof.
revert low;induction frames as[|q rest IH];intros low Links p Inside;[contradiction|].
destruct Links as(Base & _ & _ & Tail);destruct Inside as[<-|In];[exact Base|pose proof(IH _ Tail p In);lia].
Qed.
Theorem typed_finish_call_words {F}(s t:state 64 F)h hp (hdr:word 64) live kinds node sp q rest:
mapped s ->packed_walk s sp(q::rest) ->has_word s(strlit "nd")node ->
split_path_pool s h hp live kinds ->live node ->w2n hdr<=w2n h ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->finish_data s q node ->
evaluate(fill_finish_call,s)=(None,t) ->forall a,In a(q::rest) \/encoding_table_word(w2n hdr)a ->memory t a=memory s a.
Proof.
intros M (_ & Low & Top & Links) Nd Pool InN Below Fit Scratch Data E a Region.
change(has_word s(strlit "top")q)in Top.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Fr:has_word en(strlit "fr")q)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:has_word en(strlit "node")node)by reflexivity.
assert(P:caller_finish_permission en node(word_points_to a(memory s a))).
{ apply(pool_finish_permission en h hp hdr live kinds node a (memory s a) Pool InN Below Fit Scratch).
destruct Region as[Member|T];[right;pose proof(packed_links_above _ _ _ Links a Member);change(2952790016<=w2n sp)in Low;change(2952790016<=w2n a);lia|left;exact T]. }
exact(node_finish_frame_rule en mid node q (word_points_to a(memory s a)) rv M Fr N Data P eq_refl Run).
Qed.
End Qzb5c.

Module Qzb5d.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qz1a0 Qzb0 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46 Qz61d.
Import Qz423 Qz2c0 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e Qz923.
Import Qza4f Qz72e Qz3f6 Qz463 Qz382 Qz1e2 ProtectedGlobal Qz258.
Import Qzb56 Qzb58 Qzb59 Qzb55 Qzb5a Qz3f0 Qz41e Qz5ef Qzaf.
Theorem returning_fill_from_finish_words {F}(start s t:state 64 F)hp node hdr ret:
mapped start ->reached Qz15.entry_call start(function_body guestFn__node_rlp_fill)s ->
guest_arenas s ->heap_ptr_at s hp ->has_word s(strlit "node")node ->w2n hdr<=w2n hp ->
root_encoding_layout s hdr ->evaluate(function_body guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
(forall head fr,reached (function_body guestFn__node_rlp_fill) s fill_encoding_loop head ->packed_walk head fr[fr] ->
memory head(fr+n2w 8)%w=Word node ->(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) ->
finish_frame_words fill_encoding_loop head (w2n hdr)) ->root_encoding_layout t hdr.
Proof.
intros M At A Hp Node Low Layout Run Finish.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_fill_walk_from (function_body guestFn__node_rlp_fill) s s t node hp ret Ms A Hp Node (reached_root _ _) Run)as(fr & head & post & Hit & Walk & Packed & Child & Older & Exit & Arenas & (next & Ptr & Floor & Cap)).
pose proof(returning_encoding_loop fill_encoding_loop head head post (w2n hdr) fr [fr] (reached_root _ _) (path_mapped _ _ _ _ Ms Hit) Arenas ltac:(exists next;split;[exact Ptr|lia]) Packed (Finish head fr Hit Packed Child Older) Walk)as Keep.
apply(fill_layout_from_table s t hdr ret Ms Layout Run);destruct Layout as(base & _ & _ & _ & _ & Tab).
apply(sponge_block_table_frame s t hdr hdr Tab(N.le_refl _));[|exact(proj1(evaluate_invariants _ _ _ _ Run))|].
- exact(full_globals_sound _ _ (preserves_key_sound (strlit "bs") 12)(function_body guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity) s t _ (proj1 Ms) Run).
- intros a Above Below;rewrite Exit,Keep by exact(conj Above Below);apply Older;lia.
Qed.
End Qzb5d.

Module Qzb5e.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qz1a0 Qzb0 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46 Qz61d.
Import Qz423 Qz2c0 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e Qz923.
Import Qza4f Qz72e Qz3f6 Qz463 Qz382 Qz1e2 ProtectedGlobal Qz258.
Import Qzb56 Qzb58 Qzb59 Qzb55 Qzb5a Qz3f0 Qz41e Qz5ef Qzaf.
Import Qz384 Qz7cd Qz7ca Qzb5c Qzb5d Qz41a Qz452 Qzb57.
Definition indexed_finish_inputs {F}(start:state 64 F)h (hdr:word 64)lo:=forall s hp live kinds node,
reached Qz15.entry_call start(function_body guestFn__node_rlp_fill)s ->lo<=clock s ->split_path_pool s h hp live kinds ->
live node ->has_word s(strlit "node")node ->memory s(node+n2w 8)%w=Word(n2w 0) ->root_encoding_layout s hdr ->
forall z rv,evaluate(function_body guestFn__node_rlp_fill,s)=(Some(panSem.Return rv),z) ->
forall head fr,reached (function_body guestFn__node_rlp_fill) s fill_encoding_loop head ->packed_walk head fr[fr] ->
memory head(fr+n2w 8)%w=Word node ->(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) ->
forall u sp q rest popped mid,reached fill_encoding_loop head walk_choice u ->packed_walk u sp(q::rest) ->reached walk_choice u fill_pop_arm u ->evaluate(fill_pop_arm,u)=(None,popped) ->evaluate(fill_finish_call,u)=(None,mid) ->
exists hp' local_live local_kinds nd,split_path_pool u h hp' local_live local_kinds /\local_live nd /\has_word u(strlit "nd")nd /\w2n hp'<=w2n heap_limit /\finish_data u q nd.
Theorem timed_fill_from_finish_inputs {F}(start:state 64 F)h hdr lower:
mapped start ->base_addr start=n2w sourceBase ->w2n hdr<=w2n h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
indexed_finish_inputs start h hdr lower ->forall en,lower<=clock en ->indexed_encoding_fill_at start h hdr en.
Proof.
intros M Base Low Prior Saved Inputs en Time z hp live kinds node rv At Pool In Nd Miss Layout E.
assert(Heap:heap_ptr_at en hp)by(destruct Pool as(o & d & sec & P & _);exact P).
assert(Floor:w2n hdr<=w2n hp)by(destruct Pool as(o & d & sec & _ & _ & _ & R & _);lia).
apply(returning_fill_from_finish_words start en z hp node hdr rv M At (consumer_arenas start en (function_body guestFn__node_rlp_fill) lower M Base Prior Saved eq_refl At Time)Heap Nd Floor Layout E).
intros head fr Hit Packed Child Older u sp q rest Site Stack popped Actual Pop mid Run a Region.
destruct(Inputs en hp live kinds node At Time Pool In Nd Miss Layout z rv E head fr Hit Packed Child Older u sp q rest popped mid Site Stack Actual Pop Run)as(next & lv & kd & nd & Pu & Member & N & Fit & Data).
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Hit Site))as Global.
exact(typed_finish_call_words u mid h next hdr lv kd nd sp q rest (path_mapped _ _ _ _ M Global) Stack N Pu Member Low Fit (source_trie_workspace start u walk_choice M Base eq_refl Global) Data Run a Region).
Qed.
End Qzb5e.

Module Qzb5f.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb33 Qzb34 Qzb3b Qz1a0 Qz9b Qz1e2 Qz8a Qz8e.

Import Qzb3d Qzb31 Qz6a6 Qzc Qz5cd.
Lemma withdrawal_guard_value {F}(s:state 64 F) j n:
j<=n ->n<=2^32 ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->
eval s(payload_count_guard "nwd")=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I Nn;cbn [payload_count_guard loc eval];rewrite I,Nn;cbn [asm.word_cmp ValWord];rewrite word_lt_Zs.
pose proof(signed_index_Z(n2w j:word 64));pose proof(signed_index_Z(n2w n:word 64));unfold signed_index in *;
change(INT_MIN 64) with 9223372036854775808 in *;change(2^32) with 4294967296 in Cap;
rewrite !w2n_n2w in *;change(dimword 64) with 18446744073709551616 in *;
repeat rewrite N.mod_small in * by lia.
destruct(Z.ltb_spec (Zs(n2w j:word 64))(Zs(n2w n:word 64))), (N.ltb_spec j n);try reflexivity;lia.
Qed.

Theorem withdrawal_loop_descriptors {F}(s t:state 64 F) base hp j n:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n base+n*16<=w2n hp ->
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->
has_word s(strlit "i")(n2w j) ->has_word s(strlit "nwd")(n2w n) ->j<=n ->n<=2^32 ->
withdrawal_prefix s base n j (w2n hp) ->evaluate(withdrawals_loop,s)=(None,t) ->
exists top,heap_ptr_at t top /\w2n hp<=w2n top<=w2n heap_limit /\withdrawal_prefix t base n n(w2n top) /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j;remember(clock s) as fuel;revert s Heqfuel.
induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> hp j M H Cap Room Arr I Nn Le Bound Prefix Run.
change(evaluate(While(payload_count_guard "nwd")withdrawal_row,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(withdrawal_guard_value s j n Le Bound I Nn)in Run.
destruct(j<?n)eqn:Cmp.
2:{ change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Run;injection Run as <-;apply N.ltb_ge in Cmp;assert(j=n)by lia;subst j.
exists hp;split;[exact H|split;[lia|split;[exact Prefix|auto]]]. }
apply N.ltb_lt in Cmp;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(withdrawal_row,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(byte_flow_sound withdrawal_row eq_refl _ _ _ Step) as Bad;destruct r;try discriminate Run;contradiction. }
destruct(withdrawal_prefix_step (dec_clock s) z hp base j n M H Cap Room Arr I Cmp Prefix Step) as(Pz & G & Grow & Limit & Iz & Older).
set(next:=heap_next hp(n2w 64)) in *.
assert(Hz:heap_ptr_at z next) by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Az:FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base)) by(rewrite G,FLOOKUP_UPDATE;exact Arr).
assert(Nz:has_word z(strlit "nwd")(n2w n)) by(unfold has_word;rewrite(framed_sound (strlit "nwd") withdrawal_row eq_refl _ _ _ Step Logic.I);exact Nn).
pose proof(evaluate_clock _ _ _ _ Step) as Spent;change(clock z<=clock s-1) in Spent.
destruct(IH (clock z) ltac:(lia) z eq_refl next (j+1) (mapped_preserved _ _ _ _ Step M) Hz Limit ltac:(lia) Az Iz Nz ltac:(lia) Bound Pz Run)
as(top & Ht & Limits & Pt & Keys & Low).
exists top;split;[exact Ht|split;[lia|split;[exact Pt|split]]].
- intros key K;rewrite Keys by exact K;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity.
- intros a Old;exact(eq_trans(Low a Old)(Older a Old)).
Qed.
End Qzb5f.

Module Qzb60.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb33 Qzb34 Qzb3b Qz1a0 Qz9b Qz1e2 Qz8a Qz8e.

Import Qzb3c Qzb3d Qzb31 Qz6a6 Qzc Qz5cd.

Theorem withdrawal_loop_older_words {F}(s t:state 64 F) base hp j:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n base<=w2n hp ->j<=w2n hp ->
FLOOKUP(globals s)(strlit "wd_rlp_slices")=Some(ValWord base) ->has_word s(strlit "i")(n2w j) ->
evaluate(withdrawals_loop,s)=(None,t) ->
exists top,heap_ptr_at t top /\w2n hp<=w2n top<=w2n heap_limit /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j;remember(clock s) as fuel;revert s Heqfuel.
induction fuel as[fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> hp j M H Cap Low J Arr I Run.
change(evaluate(While(payload_count_guard "nwd")withdrawal_row,s)=(None,t)) in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s(payload_count_guard "nwd"))as[[[w]| |]|];try discriminate Run.
destruct(negb _);[|injection Run as <-;exists hp;split;[exact H|split;[lia|auto]]].
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(withdrawal_row,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(byte_flow_sound withdrawal_row eq_refl _ _ _ Step) as Bad;destruct r;try discriminate Run;contradiction. }
destruct(withdrawal_row_effect (dec_clock s) z hp base (n2w j) M H Cap Arr I Step)
as(size & Size & G & Grow & Limit & Iz & _ & _ & Older).
rewrite word_add_n2w in Iz;rewrite word_mul_n2w in Older;fold(withdrawal_slot base j) in Older.
assert(Fit:w2n base+(j+1)*16<dimword 64) by(change(w2n heap_limit) with 2952790016 in Cap;change(dimword 64) with 18446744073709551616;lia).
destruct(withdrawal_slot_position base (j+1) j ltac:(lia) Fit) as(A & B).
set(next:=heap_next hp(n2w 64)) in *.
assert(Hz:heap_ptr_at z next) by(unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Az:FLOOKUP(globals z)(strlit "wd_rlp_slices")=Some(ValWord base)) by(rewrite G,FLOOKUP_UPDATE;exact Arr).
pose proof(evaluate_clock _ _ _ _ Step) as Spent;change(clock z<=clock s-1) in Spent.
destruct(IH (clock z) ltac:(lia) z eq_refl next (j+1) (mapped_preserved _ _ _ _ Step M) Hz Limit ltac:(lia) ltac:(lia) Az Iz Run)
as(top & Ht & Limits & Keys & Before).
exists top;split;[exact Ht|split;[lia|split]].
- intros key K;rewrite Keys by exact K;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity.
- intros a Old;rewrite Before by exact Old;apply Older;[lia|intro Eq;subst a;lia|intro Eq;subst a;lia].
Qed.
End Qzb60.

Module Qzb61.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb33 Qzb34 Qzb3b Qz1a0 Qz9b Qz1e2 Qz8a Qz8e.
Import Qzb3d Qzb5f Qzb31 Qz2bf Qz2ef Qza2a Qz432 Qz1dd Qz1d6 Qz1e3 Qza02 Qz1d0 Qz5cd Qzc7 Qza29 Qz7ca Qz61d Qz9f9 Qz2c0 Qza19 Qz1ee.
Import Qzb60.
Theorem header_withdrawal_builder_state {F}(s t:state 64 F) hdr wd ret:
mapped s ->allocated_through(w2n hdr)(globals s) ->has_word s(strlit "wr")wd ->
evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->
exists base top count u last,reached after_header_trie s withdrawal_builder_tail u /\
evaluate(withdrawal_builder_tail,u)=(Some(panSem.Return ret),last) /\
eval s(header_load(strlit "pl")56)=Some(ValWord count) /\
FLOOKUP(globals u)(strlit "wd_rlp_slices")=Some(ValWord base) /\has_word u(strlit "nwd")count /\has_word u(strlit "wr")wd /\
heap_ptr_at u top /\w2n hdr<=w2n base<=w2n top /\w2n top<=w2n heap_limit /\
(sponge_block_table s hdr ->sponge_block_table u hdr).
Proof.
intros M Floor D Run.
destruct(reached_withdrawal_array s t hdr wd ret M Floor D Run)as(n & base & hp & head & last & Hit & Phase & Val & I & Nn & W & Array & Hp & Low & Room & Cap & Table).
change(evaluate(Seq withdrawals_loop withdrawal_builder_tail,head)=(Some(panSem.Return ret),last))in Phase.
destruct(Qzc7.seq_return_after withdrawals_loop _ head last ret (fun x y v X=>byte_flow_sound withdrawals_loop eq_refl x y _ X) Phase)as(u & Loop & Tail).
destruct(withdrawal_loop_older_words head u base hp 0 (path_mapped _ _ _ _ M Hit) Hp Cap ltac:(lia) ltac:(lia) Array I Loop)
as(top & Ht & TRange & Keys & Older).
exists base,top,n,u,last;split;[eapply reached_child;[exact Hit|apply seq_right_run;exact Loop]|split;[exact Tail|split;[exact Val|split]]].
- rewrite Keys by discriminate;exact Array.
- assert(Nu:has_word u(strlit "nwd")n) by(unfold has_word;rewrite(framed_sound(strlit "nwd")withdrawals_loop eq_refl _ _ _ Loop Logic.I);exact Nn).
assert(Wu:has_word u(strlit "wr")wd) by(unfold has_word;rewrite(framed_sound(strlit "wr")withdrawals_loop eq_refl _ _ _ Loop Logic.I);exact W).
split;[exact Nu|split;[exact Wu|split;[exact Ht|split;[lia|split;[lia|]]]]].
intro Tab;apply(sponge_block_table_frame head u hdr hdr (Table Tab)(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Loop))|intros a _ H;apply Older;lia].
Qed.
End Qzb61.

Module Qzb62.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Import Qza4d Qzb2b Qza29 Qzb2c Qzb2f Qza2a Qz7d9 Qza17 Qz9f9 Qz3b0 Qza16.
Import Qz9b Qzb0.
Import Qz2c0 Qzb30.
Import Qzb31 Qzb32.
Import Qzb33 Qzb61 Qzb5e Qza14.
Theorem returning_withdrawals_trie input ctxt s0 k s t hdr wd ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_header_trie s ->
allocated_through(w2n hdr)(globals s) ->has_word s(strlit "wr")wd ->w2n hdr<=w2n wd ->w2n wd+32<=dimword 64 ->
evaluate(after_header_trie,s)=(Some(panSem.Return ret),t) ->
exists u last,reached after_header_trie s after_withdrawal_trie u /\evaluate(after_withdrawal_trie,u)=(Some(panSem.Return ret),last) /\
allocated_through(w2n hdr)(globals u) /\(sponge_block_table s hdr ->
(eval s(header_load(strlit "pl")56)=Some(ValWord(n2w 0)) ->sponge_block_table u hdr) /\
(forall lower,lower<=clock t ->unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
(forall h,w2n hdr<=w2n h ->indexed_finish_inputs start h hdr lower) ->sponge_block_table u hdr)).
Proof.
intros D start At Floor W Low Fit E.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(header_withdrawal_builder_state s t hdr wd ret (path_mapped _ _ _ _ M At) Floor W E)
as(base & top & n & b & last & Hit & Phase & Count & Arr & Nn & Wb & Hp & Before & Limit & Table).
set(args:=[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]:list(exp 64)).
destruct(returning_sequence (Call(Some(None,None))(strlit "build_mpt_indexed")args) after_withdrawal_trie b last ret eq_refl Phase)as(u & Call & Tail).
assert(Next:reached after_header_trie s after_withdrawal_trie u) by(eapply reached_child;[exact Hit|apply seq_right_run;exact Call]).
pose proof(reached_exit_clock _ _ _ _ Next)as Time;rewrite E in Time;cbn[snd]in Time.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mb.
assert(Credit:allocated_through(w2n hdr)(globals b))by(exists top;split;[exact Hp|lia]).
exists u,last;split;[exact Next|split;[exact Tail|split;[exact(indexed_call_heap_floor b u args (w2n hdr)(proj1 Mb) Credit Call)|]]].
intro Tab;specialize(Table Tab);split.
- intro Empty;rewrite Empty in Count;injection Count as <-.
exact(empty_indexed_call_table b u (Var Global(strlit "wd_rlp_slices"))(Var Local(strlit "nwd"))(Var Local(strlit "wr")) wd hdr Mb Credit Table Nn Wb Low Fit Call).
- intros lower Cut Prior Saved Fill.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as(vs & pc & ls & sh & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Enter:reached Qz15.entry_call start(function_body guestFn_build_mpt_indexed)entry).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Call)]]. }
change(extra.OPT_MMAP(eval b)[Var Global(strlit "wd_rlp_slices");Var Local(strlit "nwd");Var Local(strlit "wr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Arr,Nn,Wb in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look].
assert(O:has_word entry(strlit "out")wd)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
eapply(timed_returning_indexed_builder_table input ctxt s0 k entry mid hdr wd lower rv D Enter Prior Saved (fun h L=>timed_fill_from_finish_inputs start h hdr lower M(declaration_base _ _ _ D)L Prior Saved(Fill h L)) Credit Table O Low Fit Body).
change(clock t<=clock mid)in Time;lia.
Qed.
End Qzb62.

Module Qzb63.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qza33 Qza32 Qza31 Qzb3d Qz9b Qz1a0.
Import Qzb3e Qz5cd Qza30 Qza2f.
Theorem request_loop_descriptors {F}(s t:state 64 F) base hp j n:
mapped s ->has_word s(strlit "arr")base ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "n")(n2w n) ->
n<=j<=5 ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n base+80<=w2n hp ->
request_prefix s base n(w2n hp) ->evaluate(request_array_loop,s)=(None,t) ->
exists top count,count<=5 /\has_word t(strlit "arr")base /\has_word t(strlit "n")(n2w count) /\heap_ptr_at t top /\
w2n hp<=w2n top<=w2n heap_limit /\request_prefix t base count(w2n top) /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
revert hp j n;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> hp j n M Arr I Nn B H Cap Room Prefix Run.
set(g:=Cmp asm.Less (loc "i")(Const(n2w 5)):exp 64).
change(evaluate(While g request_array_row,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On.
2:{ injection Run as <-;exists hp,n;split;[lia|split;[exact Arr|split;[exact Nn|split;[exact H|split;[lia|split;[exact Prefix|auto]]]]]]. }
assert(Lt:j<5).
{ destruct(N.eq_dec j 5)as[->|Ne];[|lia].
unfold g in G;cbn[eval loc]in G;rewrite I in G;change(Some(@ValWord 64(n2w 0))=Some(ValWord w))in G;injection G as <-;discriminate On. }
destruct(clock s=?0)eqn:Time;[discriminate Run|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in Run.
destruct(evaluate(request_array_row,dec_clock s))as[[r|]z]eqn:Step in Run.
{ pose proof(byte_flow_sound request_array_row eq_refl _ _ _ Step)as Bad;destruct r;try discriminate Run;contradiction. }
destruct(request_row_prefix (dec_clock s) z base hp n M Arr Nn ltac:(lia) H Cap Room Prefix Step)
as(next & c & Len & Nz & Pz & Hz & Lz & Keys & Older).
pose proof(counter_effect_sound(strlit "i")request_array_row 1 (proj2 request_counter_checks)(dec_clock s)(n2w j) I)as Iz.
rewrite Step in Iz;change(has_word z(strlit "i")(n2w j+n2w 1)%w)in Iz;rewrite word_add_n2w in Iz.
pose proof(counter_effect_sound(strlit "arr")request_array_row 0 eq_refl(dec_clock s)base Arr)as Az.
rewrite Step in Az;change(has_word z(strlit "arr")(base+n2w 0)%w)in Az;rewrite(proj1 WORD_ADD_0)in Az.
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock s-1)in Spent.
destruct(IH(clock z)ltac:(lia) z eq_refl next (j+1) c (mapped_preserved _ _ _ _ Step M) Az Iz Nz ltac:(lia) Hz ltac:(lia) ltac:(lia) Pz Run)
as(top & count & Bound & At_ & Nt & Ht & Range & Pt & Kg & L).
exists top,count;split;[exact Bound|split;[exact At_|split;[exact Nt|split;[exact Ht|split;[lia|split;[exact Pt|split]]]]]].
- intros key K;exact(eq_trans(Kg key K)(Keys key K)).
- intros a Low;exact(eq_trans(L a Low)(Older a Low)).
Qed.
End Qzb63.

Module Qzb64.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qza30 Qzb39 Qz9b Qz1a0 Qz99 Qz8a Qz8e Qz5cd Qzc7 Qz72e Qz3f6 Qzed.
Import Qzb63 Qzb3e.
Theorem framed_request_array {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_encode_execution_requests,s)=(Some(panSem.Return ret),t) ->
exists n top,n<=5 /\ret=panSem.RStruct[ValWord hp;ValWord(n2w n)] /\heap_ptr_at t top /\w2n hp+80<=w2n top<=w2n heap_limit /\ request_prefix t hp n(w2n top) /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Cap E.
destruct(exact_allocate_binding s t (strlit "arr") (Panop Mul[Const(n2w 5);Const(n2w 16)]) request_array_body 80 hp ret M H Cap
ltac:(vm_compute;reflexivity) eq_refl E)as(b & last & Mb & Lb & Mem & Hb & Room & Limit & Body & Mt & Gt & Gb).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(z & f & [= <-] & Body2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body2)as(z & fin & [= <-] & Phase & ->).
lazymatch type of Phase with evaluate(_,?en)=_=>set(head:=en)in Phase end.
destruct(Qzc7.seq_return_after request_array_loop _ head fin ret (fun x y v X=>byte_flow_sound request_array_loop eq_refl x y _ X) Phase)as(u & Loop & Ret).
assert(N0:has_word head(strlit "n")(n2w 0))by reflexivity.
assert(A0:has_word head(strlit "arr")hp).
{ unfold head,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lb,FLOOKUP_UPDATE;reflexivity. }
assert(Prefix:request_prefix head hp 0(w2n(heap_next hp(n2w 80))))by(intros a Lt;lia).
destruct(request_loop_descriptors head u hp (heap_next hp(n2w 80)) 0 0 Mb A0 eq_refl N0 ltac:(lia) Hb Limit Room Prefix Loop)
as(top & n & Bound & A & Nu & Hu & Bounds & Pu & Keys & Older).
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval OPT_MMAP]in Ret;rewrite A,Nu in Ret;injection Ret as <- <-.
exists n,top;split;[exact Bound|split;[reflexivity|split;[unfold heap_ptr_at;rewrite Gt;exact Hu|split;[lia|split]]]].
- unfold request_prefix;rewrite Mt;exact Pu.
- split.
+ intros key K;rewrite Gt;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Keys by exact K;
change(FLOOKUP(globals b)key=FLOOKUP(globals s)key);rewrite Gb,FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity.
+ intros a Low;rewrite Mt;change(memory u a=memory s a);rewrite Older by exact Low;exact(f_equal(fun m=>m a)Mem).
Qed.
End Qzb64.

Module Qzb65.
Import Qz87e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dd Qz15 Qzf Qzd Qzb Qz1d6 Qz1d0 Qz351 Qz509 Qz34e Qz894 Qz893 Qz891 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz22 Qz8e Qz344 Qz197 Qz8a Qz385 Qz1e Qz3aa Qz895 Qz896 Qz897 Qz898 Qz734 Qzc4.
Import lemmas.
Import Qz899 Qz102 Qz3a9 Qz2fc Qz101 Qz5cd Qz735 Qz89d Qz8a1 Qzf5.
Import Parameters.
Import Qz8a2 Qz735 Qz310 Qz342 Qz33f Qz30c Qz102 Qz30f.
Import Qz89b Qz89c Qz89d Qz8a1 Qz89a Qz8a0 Qzcb.
Import Qz8a7 Qz8a9 Qz8a8 Qz45e Qz428 Qz3c6 Qz424 Qz422 Qz8b1 Qz8b2 Qz8af Qz434 Qz96 Qz432 Qz8b3 Qz8a6.
Import Parameters.
Import Qz8b6 Qz8a1 Qz89d Qz881 Qz884 Qz8af Qz8b9 Qz8ba Qz735 Qzaf Qzb2 Qz8a Qz8e Qz8ab Qz880 Qzed Qz45b.
Import Qz8bb Qz733 Qz3aa Qz882 Qz722 Qz3ae Qz706 Qz730 Qz3ed Qz9c Qz3b5 Qz112.

Import Qz8c2 Qz8c1 Qz8c3 Qz895 Qz897 Qz880 Qz351 Qz856 Qz102.
Import Qz8c4 Qz9d.
Import Qz310 Qz248 Qz342 Qz6f Qz33f Qz8ba.
Import Qz8c5 Qz8c6 Qz8c7 Qz8be Qz8c0 Qz8c8 Qz885 Qz8c9 Qz1e3 Qz8b6 Qz89b.
Import Qz8d5 Qz8b2 Qzb0 Qz8b1 Qz8b4 Qz381 Qz432 Qz8a6.
Import Qz8d6.
Import Qz8db Qz8da Qz269 Qz3d3.
Import Qz8dd Qz8de Qz8d9 Qz8dc Qz8d2.
Import Qza02 Qza37 Qza35 Qz45e Qz81f Qz1bd Qzc4 Qz1e Qz1d6 Qz11 Qz45f Qz3d4 Qz12c Qz848 Qz26 Qz2ef Qz847.
Import SourceSemantics.
Import Qz422 Qza1c Qz8b3 Qza28 Qz1b8 Qz3d4 Qza25 Qz2bf Qz382 Qzed Qz2c1 Qz99 Qzfe.
Local Opaque guestAst guest_table evaluate.
Import Qza39 Qza43 Qz936 Qz754 Qz918 Qz8e9.
Import Qz2e9 Qzb0 Qza44 Qza27 Qza19 Qz9d.
Import Qza45 Qza46.
Import Qz423 Qz2c0 Qz407 Qzcc Qz9c9 Qzc7 Qz506.
Import Qza47 Qza48.
Import Qza49 Qz8dd Qz269 Qza4a Qza4b Qza4c Qza4e.
Import Qz7ca Qz61d Qz1e2 Qza4f Qzb2a Qza61 Qz923 Qz8d9 Qz8db Qz1a0 Qz8b1 Qz1ee.
Import Qzb2b Qza29 Qzb2c Qzb2f Qza2a Qz7d9 Qza17 Qz9f9 Qz3b0 Qza16.
Import Qzb5e.
Import Qzb33 Qzb62 Qza14.
Import Qzb64 Qzb3e.
Definition after_request_encoding:=match after_withdrawal_trie with DecCall _ _ _ _ q=>q|_=>Skip end.
Theorem reached_request_hash {F}(s t:state 64 F) hdr ret:
mapped s ->allocated_through(w2n hdr)(globals s) ->evaluate(after_withdrawal_trie,s)=(Some(panSem.Return ret),t) ->
exists base top n u last,reached after_withdrawal_trie s after_request_encoding u /\
evaluate(after_request_encoding,u)=(Some(panSem.Return ret),last) /\n<=5 /\
FLOOKUP(locals u)(strlit "reqs")=Some(panSem.RStruct[ValWord base;ValWord(n2w n)]) /\
heap_ptr_at u top /\w2n hdr<=w2n base /\w2n base+80<=w2n top<=w2n heap_limit /\request_prefix u base n(w2n top) /\
(forall k,k<>strlit "reqs" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
(sponge_block_table s hdr ->sponge_block_table u hdr).
Proof.
intros M (base & Hp & Low & Limit) E.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ (reached_root _ _) E)as(vs & pc & ls & sh & val & z & fin & Args & Look & Enter & Call & X & Site & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "encode_execution_requests")=Some([(strlit "rq",One)],(function_body guestFn_encode_execution_requests,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M) Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(framed_request_array en z base val M Hp Limit Call)as(n & top & Bound & -> & Hz & Range & Pref & Keys & Older)end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
exists base,top,n,u,fin;split;[exact Site|split;[exact Tail|split;[exact Bound|split;[reflexivity|split;[exact Hz|split;[exact Low|split;[exact Range|split;[exact Pref|split]]]]]]]].
- intros k K;unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || reflexivity.
- intros T;apply(sponge_block_table_frame s u hdr hdr T(N.le_refl _));[apply Keys;discriminate|exact(proj1(evaluate_invariants _ _ _ _ Call))|intros a _ B;apply Older;lia].
Qed.
End Qzb65.

Module Qzb66.
Import Qz2bf.
Import Qzb4e.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb4d Qzb53 Qzb65 Qza29 Qz3b0 Qz1d1 Qzb2e Qz248 Qz1d0.
Import Qza1d Qzb2d Qzb4a Qzb2f Qz12c Qza1e.
Example header_payload_slot_checked:byte_spine_slot at_tx_trie(strlit "pl")header_raw_decl=true.
Proof. vm_compute;reflexivity. Qed.
Theorem header_trie_payload_slot {F}(s pre:state 64 F)si pl:
mapped s ->has_word s(strlit "si")si ->memory s si=Word pl ->reached payload_header_body s indexed_transactions pre ->
has_word pre(strlit "pl")pl.
Proof.
intros M Si Obj Site;destruct header_trie_single_site as(Closed & Spine).
pose proof(spine_caller_path at_tx_trie header_trie_leaf Closed payload_header_body Spine s pre indexed_transactions (proj1 M) Site eq_refl)as Path.
change(caller_path at_tx_trie indexed_transactions pre (Dec(strlit "pl")One(header_load(strlit "si")0)header_raw_decl)s)in Path.
inversion Path;subst.
lazymatch goal with Read:eval _ _=Some ?v, Tail:caller_path _ _ _ _ _ |- _=>
destruct(scalar_load_word _ _ _ Read)as(w & ->);destruct(local_field_pointer _ _ _ _ Read)as(x & X & W);
unfold has_word in X,Si;rewrite Si in X;injection X as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <-;
unfold has_word;rewrite(byte_spine_slot_sound _ _ _ _ _ _ Tail header_payload_slot_checked);reflexivity end.
Qed.
End Qzb66.

Module Qzb67.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Parameters SourceSemantics.
Import Qz45f Qz26 Qz8a6 Qz8d9 Qza37 Qza02 Qzf2 Qz1d0 Qz15 Qz269 Qz45e.
Local Opaque guestAst.
Definition descriptor_order {F}(start:state 64 F)(hdr arr:word64):=
w2n hdr<=w2n arr \/forall key,FLOOKUP(globals(startup_mpt_state start))(strlit "mpt_key_scratch")=Some(ValWord key) ->w2n key+16<=w2n arr.
Theorem descriptor_after_row_key input ctxt s0 k row hdr arr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start trie_row row ->sponge_block_table row hdr ->descriptor_order start hdr arr ->
exists key,FLOOKUP(globals row)(strlit "mpt_key_scratch")=Some(ValWord key) /\w2n key+16<=w2n arr.
Proof.
intros D start M Base At (bs & tab & Bs & _ & _ & B & T & _) [Before|Before].
- destruct(indexed_row_key_below_block input ctxt s0 k row D At)as(key & b & K & G & Low);rewrite Bs in G;injection G as <-.
exists key;split;[exact K|lia].
- destruct(installed_index_workspace start row trie_row M Base eq_refl At)as(key & K & G & _).
exists key;split;[exact G|exact(Before key K)].
Qed.
End Qzb67.

Module Qzb68.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f5.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qzaf Qz3f6 Qz72e Qz432 Qzed Qz1e Qz1d0 Qzb54 Qz754 Qz3f8 Qz337 Qz5cd Qz2c1 Qz3d4.
Definition fill_encoding_loop:=match fill_loop_tail with Seq p _=>p|_=>panLang.Skip end.
Import Qz452.
End Qzb68.

Module Qzb69.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f5.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qz1d0 Qzb54 Qz754 Qz3f8 Qz337 Qz5cd Qz2c1 Qz3d4.
Import Qz3f6 Qz25d Qz432 Qz1e Qz1e3 Qzb55 Qzaf Qz61d Qz15 Qz1a0.
Import Qz452 Qz455 Qzb68.
End Qzb69.

Module Qzb6a.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import alignment.
Import Parameters SourceSemantics.
Import Qzb48 Qz8e9 Qz3c6 Qz44f Qz887 Qz5ee Qz428 Qz8af.
Definition indexed_cache_nodes(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=fun a=>exists n,live n /\a=(n+n2w 16)%w;holds:=fun m=>forall n,live n ->
aligned 3 n /\ordinaryDomain(n+n2w 16)%w /\w2n(theWord(m(n+n2w 16)%w))<=heapEnd|}.
intros m m' W H n In;destruct(H n In)as(Al & D & Size);split;[exact Al|split;[exact D|rewrite W;[exact Size|exists n;auto]]].
Defined.
Lemma trie_minimum_block k:32<=trie_block_bytes k.
Proof. destruct k;cbn[trie_block_bytes];lia. Qed.
Theorem indexed_branch_input {F}(s:state 64 F)h hp kinds live node:
mapped s ->w2n sponge_frontier<=w2n h ->w2n hp<=w2n heap_limit ->(forall n,live n ->w2n h+16<=w2n n) ->
trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(trie_value_assertion h kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->
live node ->kinds node=branch_block ->(forall i,i<16 ->slot_at(memory s)node i<>node) ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
branch_input s node hp sponge_state_address sponge_pad_address.
Proof.
intros M Low Cap High (Fit & Apart) Graph Values Cache In K NotSelf (_ & _ & As & Ap & S & P).
destruct(Graph node In)as(Tag & Edges);rewrite K in Tag,Edges;cbn[stored_edges]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w /\ordinaryDomain(node+n2w 168)%w /\indexed_value_range h (theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_ & _ & Length & Value).
assert(Geo:forall c,live c ->32<=trie_block_bytes(kinds c) /\w2n c+trie_block_bytes(kinds c)<=w2n hp /\w2n h+16<=w2n c)
by(intros c H;auto using trie_minimum_block).
destruct(Geo node In)as(_ & Size & Above);rewrite K in Size;cbn[trie_block_bytes]in Size.
pose proof(Cache node In)as(Al & _).
apply(branch_pool_input s (fun c=>live c /\c<>node) node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n sponge_frontier)with 2701132496 in Low;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom & VL & VH);split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|left;lia]]].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+ intros c (Ic & Ne);destruct(Geo c Ic)as(Min & FitC & Hi);destruct(Cache c Ic)as(_ & Dom & Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact Len|]]]]].
intros Pos;destruct(Value Pos)as(_ & _ & VH);left;lia.
+ intros c d (Ic & _) (Id & _);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold disjoint_intervals;lia].
Qed.
End Qzb6a.

Module Qzb6b.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import alignment.
Import Parameters SourceSemantics.
Import Qzb6a Qzb48 Qz8e9 Qz3c6 Qz44d Qz723 Qz428 Qz8af Qz318.
Theorem indexed_extension_input {F}(s:state 64 F)(h hp:word64) kinds live node child:
mapped s ->w2n sponge_frontier<=w2n h ->w2n hp<=w2n heap_limit ->(forall n,live n ->w2n h+16<=w2n n) ->
trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->
live node ->kinds node=extension_block ->memory s(node+n2w 48)%w=Word child ->child<>n2w 0 ->child<>node ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
extension_input s node hp sponge_state_address sponge_pad_address.
Proof.
intros M Low Cap High (Fit & Apart) Graph Cache In K Ptr Non Ne (_ & _ & As & Ap & S & P).
destruct(Graph node In)as(Tag & Edge);rewrite K in Tag,Edge;cbn[stored_edges]in Edge;rewrite Ptr in Edge.
assert(Ic:live child)by(destruct Edge as[Z|I];[contradiction|exact I]).
destruct(Cache node In)as(Al & _);destruct(Cache child Ic)as(_ & Dom & Len).
assert(T:memory s node=Word(n2w 2))by(destruct(memory s node)as[w];change(w=n2w 2)in Tag;rewrite Tag;reflexivity).
pose proof(Fit node In)as Fn;rewrite K in Fn;cbn[trie_block_bytes]in Fn.
pose proof(Fit child Ic)as Fc;pose proof(trie_minimum_block(kinds child))as Min;pose proof(High node In)as N;pose proof(High child Ic)as Ch.
apply(extension_geometry_input s node child hp sponge_state_address sponge_pad_address).
- unfold extension_geometry;split;[exact Cap|split;[exact Fn|split;[lia|split]]].
+ destruct(Apart child node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X].
+ repeat split;try assumption;lia.
- exact T.
- exact Ptr.
- rewrite(proj2 M);apply heap_word_access.
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);change sourceBase with 2701131776;change(w2n sponge_frontier)with 2701132496 in Low;lia.
+ rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Cap;lia.
+ apply aligned_iff;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);apply aligned_iff in Al;change(w2n node mod 8=0)in Al;change((w2n node+48)mod 8=0);lia.
- exact Dom.
- exact Len.
Qed.
End Qzb6b.

Module Qzb6c.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import alignment.
Import Parameters SourceSemantics.
Import Qzb6a Qzb6b Qz8e9 Qz3c6 Qz44d Qz44b Qz428 Qz8af Qz318 Qz422 Qz42f.
Theorem null_indexed_extension {F}(s:state 64 F)node hp:
mapped s ->w2n sponge_frontier<=w2n node ->aligned 3 node ->w2n node+56<=w2n hp ->w2n hp<=w2n heap_limit ->
memory s node=Word(n2w 2) ->memory s(node+n2w 48)%w=Word(n2w 0) ->
extension_input s node hp sponge_state_address sponge_pad_address.
Proof.
intros M Low Al Room Cap Tag Ptr;change(w2n sponge_frontier)with 2701132496 in Low;change(w2n heap_limit)with 2952790016 in Cap.
assert(A:forall i,i<=48 ->w2n(node+n2w i)%w=w2n node+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(D:memaddrs s(node+n2w 48)%w).
{ rewrite(proj2 M);apply heap_word_access;[rewrite A by lia;change sourceBase with 2701131776;lia|rewrite A by lia;change scratchStart with 2952790016;lia|apply aligned_iff;rewrite A by lia;apply aligned_iff in Al;change(w2n node mod 8=0)in Al;change((w2n node+48)mod 8=0);lia]. }
set(z:=n2w 0:word64);destruct(memory s z)as[tag]eqn:Z;destruct(memory s(z+n2w 16)%w)as[len]eqn:L.
exists z,tag,len;split;[exact Tag|split;[exact Room|split;[exact Ptr|split;[exact D|split;[exact Z|split;[exact L|]]]]]].
assert(X:forall a,extension_cells node z a ->(w2n a=w2n node+48 \/w2n a=0 \/w2n a=16)).
{ intros a [<-|[<-|[<-|[]]]];[left;apply A;lia|right;left;reflexivity|right;right;reflexivity]. }
split;[intros a In;destruct(X a In)as[H|[H|H]];lia|].
split;[vm_compute;reflexivity|split;[vm_compute;reflexivity|split;[vm_compute;discriminate|split;[vm_compute;discriminate|]]]].
assert(Outside:forall a,cells(saved_extension_cells(memory s)node z)a ->
(w2n a=0 \/w2n a=16 \/w2n a=w2n node+48 \/2952790016<=w2n a)).
{ intros a [In|Big];[destruct(X a In);tauto|change(2952790016<=w2n a)in Big;tauto]. }
split;[intros a In Over;pose proof(Outside a In);change(w2n a<2701132160+200 /\2701132160<w2n a+8)in Over;lia|].
split;[intros a In Over;pose proof(Outside a In);change(w2n a<2701132360+136 /\2701132360<w2n a+8)in Over;lia|].
split;[intros (Ne & _);exfalso;apply Ne;reflexivity|].
split;intros In;apply Outside in In;rewrite A in In by lia;lia.
Qed.
End Qzb6c.

Module Qzb6d.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import alignment.
Import Parameters.
Import Qzb6a Qzb6b Qzb6c Qzb48 Qz8e9 Qz3c6 Qz428 Qz44f Qz936 Qz452 Qz3f5 Qz3ed Qz3f8 Qz41e Qzaf Qz7cd.
Definition proper_index_edges {F}(s:state 64 F)live kinds:=forall n,live n ->match kinds n with
|hashed_block=>False|extension_block=>theWord(memory s(n+n2w 48)%w)<>n
|branch_block=>forall i,i<16 ->slot_at(memory s)n i<>n|leaf_block=>True end.
Definition indexed_node_data {F}(s:state 64 F) h live kinds:=
holds(trie_value_assertion h kinds live)(memory s) /\holds(indexed_cache_nodes live)(memory s) /\proper_index_edges s live kinds.
Theorem indexed_node_begin {F}(s:state 64 F)h hp live kinds node:
mapped s ->split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->live node ->
w2n sponge_frontier<=w2n h ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->begin_input s node hp.
Proof.
intros M Pool (V & Cache & Edges) In Low Cap Layout;destruct Pool as(o & d & sec & Heap & _ & _ & Room & _ & _ & High & _ & Blocks & Graph & _).
pose proof(Edges node In)as E;destruct(kinds node)eqn:K.
- contradiction.
- left;exact(leaf_input_from_value_graph s h hp live kinds node M Blocks ltac:(lia) Graph V In K).
- right;exists sponge_state_address,sponge_pad_address;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|left]].
destruct(memory s(node+n2w 48)%w)as[c]eqn:Child;change(c<>node)in E.
destruct(decide(c=n2w 0))as[->|Non].
+ pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[trie_block_bytes]in Size.
pose proof(High node In);pose proof(proj1(Cache node In))as Al;pose proof(proj1(Graph node In))as T;rewrite K in T.
apply(null_indexed_extension s node hp M ltac:(lia) Al Size Cap);[destruct(memory s node)as[w];change(w=n2w 2)in T;rewrite T;reflexivity|exact Child].
+ exact(indexed_extension_input s h hp kinds live node c M Low Cap High Blocks Graph Cache In K Child Non E Layout).
- right;exists sponge_state_address,sponge_pad_address;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|right;split]].
+ pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[trie_block_bytes]in Size;lia.
+ exact(indexed_branch_input s h hp kinds live node M Low Cap High Blocks Graph V Cache In K E Layout).
Qed.
End Qzb6d.

Module Qzb6e.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Qzb48 Qz8e9 Qz3c6 Qz434.
Lemma structural_cell_offset kinds live a:structural_cell kinds live a ->
exists n off,live n /\a=(n+n2w off)%w /\off+8<=trie_block_bytes(kinds n) /\
(kinds n=leaf_block ->off<48) /\(kinds n=branch_block ->off<160).
Proof.
intros(n & In & [->|Edge]).
- exists n,0;rewrite(proj1 WORD_ADD_0);split;[exact In|destruct(kinds n);cbn[trie_block_bytes];repeat split;try congruence;lia].
- destruct(kinds n)eqn:K in Edge;try contradiction.
+ exists n,48;rewrite K;repeat split;try assumption;try discriminate;cbn[trie_block_bytes];lia.
+ destruct Edge as(i & I & ->);exists n,(32+i*8);rewrite K;unfold slot_address;repeat split;try assumption;try discriminate;cbn[trie_block_bytes];lia.
Qed.
Lemma trie_value_cell_offset kinds live a:trie_value_cells kinds live a ->
exists n off,live n /\a=(n+n2w off)%w /\off+8<=trie_block_bytes(kinds n) /\
((kinds n=leaf_block /\48<=off) \/(kinds n=branch_block /\160<=off)).
Proof.
intros(n & k & In & V & Pos);destruct(kinds n)eqn:K in V;try discriminate V;injection V as <-;
destruct Pos as[->| ->].
all:eexists n;eexists;split;[exact In|split;[reflexivity|rewrite K;cbn[trie_block_bytes];intuition lia]].
Qed.
Theorem graph_value_separation (hp:word64) live kinds h:trie_blocks(w2n hp)live kinds ->
disjoint_cells(cells(trie_graph_assertion kinds live))(cells(trie_value_assertion h kinds live)).
Proof.
intros(Fit & Sep) a X V;destruct(structural_cell_offset _ _ _ X)as(n & i & Nn & A & Bi & L & B).
destruct(trie_value_cell_offset _ _ _ V)as(m & j & Mm & A' & Bj & K).
pose proof(Fit _ Nn)as Fn;pose proof(Fit _ Mm)as Fm;pose proof(w2n_lt hp)as Hp.
assert(S:w2n a=w2n n+i)by(rewrite A,frame_slot_offset;lia).
assert(T:w2n a=w2n m+j)by(rewrite A',frame_slot_offset;lia).
destruct(decide(n=m))as[->|D];[destruct K as[(Kl & J)|(Kb & J)];[specialize(L Kl)|specialize(B Kb)];lia|destruct(Sep n m Nn Mm D);lia].
Qed.
End Qzb6e.

Module Qzb6f.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import alignment.
Import Qz936 Qzb6d Qz8e9 Qzb6e Qzb48 Qzb6a Qz3c6 Qz8ea Qz434 Qz891 Qz8aa Qz91d Qz91e Qz923 Qz44f Qz856 Qz854 Qz1a0 Qz545.
Theorem frame_indexed_pool {F}(s t:state 64 F)h hp next live kinds:
split_path_pool s h hp live kinds ->indexed_node_data s h live kinds ->aligned 3 hp ->w2n hp<=w2n next ->heap_ptr_at t next ->
(forall k,k=strlit "mpt_hash_scratch" \/k=strlit "mpt_key_scratch" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
split_path_pool t h next live kinds /\indexed_node_data t h live kinds.
Proof.
intros(out & dst & sec & Hp & Hash & Idx & Room & WS & DS & Above & Sec & Blocks & Graph & Paths & High)
(Values & Cache & Edges) Al Grow Next Gl Dom Be Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite frame_slot_offset by lia;lia. }
assert(G:forall a,structural_cell kinds live a ->memory t a=memory s a).
{ intros a(n & In & Edge);pose proof(proj1 Blocks n In);destruct(structural_word_in_block(kinds n)n a ltac:(lia) Edge);apply Old;lia. }
assert(H:forall n, live n ->path_block(kinds n) ->forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n I K off O;apply Field;[exact I|destruct K as[->| ->];cbn[trie_block_bytes];lia]. }
split.
- exists out,dst,sec;split;[exact Next|rewrite !Gl by auto].
split;[exact Hash|split;[exact Idx|split;[lia|split;[exact WS|split;[exact DS|split;[exact Above|]]]]]].
split;[rewrite Old;[exact Sec|rewrite frame_slot_offset by lia;lia]|split].
+ split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)].
+ split;[exact(holds_local (trie_graph_assertion kinds live) (memory s) (memory t) G Graph)|split].
* intros n I K;destruct(Paths n I K)as(key & len & P & L & V & Away);exists key,len.
rewrite !H by(assumption || auto);split;[exact P|split;[exact L|split;[|exact Away]]].
destruct V as[Z|(Fit & Bytes)];[left;exact Z|right;split;[lia|]].
assert(Nib:forall a,nibble_cells key(w2n len)a ->memory t a=memory s a).
{ intros a Cell;pose proof(nibble_cells_below key len(w2n hp)a Fit Limit Cell);apply Old.
assert(A:aligned 3 a)by(destruct Cell as(i & _ & ->);unfold byte_align;apply aligned_align).
apply aligned_iff in Al,A;change(w2n hp mod 8=0)in Al;change(w2n a mod 8=0)in A;lia. }
pose proof(holds_local (nibble_assertion(memaddrs s)(be s)key(w2n len)) _ _ Nib Bytes)as Fm.
intros i I0;destruct(Fm i I0)as(w & W & Small);exists w;split;[unfold loaded_byte;rewrite Dom,Be;exact W|exact Small].
* intros n I K key len P L;rewrite H in P,L by(assumption || auto);exact(High n I K key len P L).
- split.
+ apply(holds_local (trie_value_assertion h kinds live)(memory s)(memory t));[|exact Values];intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & I & -> & Fit & _);exact(Field n off I Fit).
+ split.
* apply(holds_local (indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n & I & ->);apply Field;[assumption|pose proof(trie_minimum_block(kinds n));lia].
* intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
-- rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
-- intros i B;unfold slot_at;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
End Qzb6f.

Module Qzb70.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qz257 Qz383 Qz1d0.
Definition fill_workspace_callee (f:funname):bool:=List.existsb (fun k=>bool_decide(f=k))
(strlit "alloc"::strlit "scratch_alloc"::strlit "scratch_mark"::strlit "scratch_release"::strlit "trap_with"::fill_helpers).
Lemma fill_workspace_closed key:key=strlit "mpt_hash_scratch" \/key=strlit "mpt_key_scratch" ->
List.forallb(entry_ok key fill_workspace_callee)(functions guestAst)=true /\
keeps_key key fill_workspace_callee (function_body guestFn__node_rlp_fill)=true.
Proof. intros [->| ->];vm_compute;auto. Qed.
Theorem reached_fill_workspace {F}(s t:state 64 F)p key:
code s=guest_table ->reached(function_body guestFn__node_rlp_fill)s p t ->
key=strlit "mpt_hash_scratch" \/key=strlit "mpt_key_scratch" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C At K;destruct(fill_workspace_closed key K)as(Closed & Root).
exact(proj2(reached_keeps_key key fill_workspace_callee Closed _ _ _ _ C Root At)).
Qed.
End Qzb70.

Module Qzb71.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Parameters.
Import Qzc7 Qz3ed Qz3ee Qz3ec Qz40c Qz3d4 Qz8a Qzb54 Qz3f5 Qz1a0 Qz3f1 Qz384 Qzb4.
Lemma begin_call_cursor {F}(s t:state 64 F)kf kn fr node hp:
code s=guest_table ->has_word s kf fr ->has_word s kn node ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
w2n heap_limit<=w2n fr ->w2n fr+48<=dimword 64 ->
evaluate(Call(Some(None,None))(strlit "_node_rlp_begin")[Var Local kf;Var Local kn],s)=(None,t) ->
memory t(fr+n2w 16)%w=memory s(fr+n2w 16)%w.
Proof.
intros C Fr Node Hp Fit Low Room Run;destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & sh & ret & u & Args & L & Exec & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Fr,Node in Args;injection Args as <-.
rewrite C in L;destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ begin_lookup_fields L)as(-> & -> & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Fe:has_word en(strlit "fr")fr)by(unfold en,has_word;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
apply(begin_preserves_separated en u hp fr ret C Hp Fit Fe Exec);try(unfold outside_compact_heap;right;rewrite frame_slot_offset by lia;lia);
intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
Theorem root_setup_cursor {F}(s t:state 64 F)fr node hp:
code s=guest_table ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->heap_ptr_at s hp ->
w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n fr ->w2n fr+48<=dimword 64 ->
evaluate(root_setup,s)=(None,t) ->memory t(fr+n2w 16)%w=Word(n2w 0).
Proof.
intros C Fr Node Hp Cap Low Room Run;destruct(seq_done _ _ _ _ Run)as(x & S0 & R);destruct(seq_done _ _ _ _ R)as(y & S8 & E);destruct(seq_done _ _ _ _ E)as(u & S16 & Call).
destruct(header_store s x _ fr 0 (panLang.Const(n2w 0))(n2w 0) Fr eq_refl S0)as(Lx & Gx & _).
assert(Fx:has_word x(strlit "fr")fr)by(unfold has_word;rewrite Lx;exact Fr).
assert(Nx:has_word x(strlit "node")node)by(unfold has_word;rewrite Lx;exact Node).
destruct(header_store x y _ fr 8 (Var Local(strlit "node"))node Fx Nx S8)as(Ly & Gy & _).
assert(Fy:has_word y(strlit "fr")fr)by(unfold has_word;rewrite Ly,Lx;exact Fr).
destruct(header_store y u _ fr 16 (panLang.Const(n2w 0))(n2w 0) Fy eq_refl S16)as(Lu & Gu & W).
rewrite(begin_call_cursor u t (strlit "fr")(strlit "node") fr node hp);try assumption.
- rewrite W;destruct(decide _);congruence.
- rewrite(evaluate_code_invariant _ _ _ _ S16),(evaluate_code_invariant _ _ _ _ S8),(evaluate_code_invariant _ _ _ _ S0);exact C.
- unfold has_word;rewrite Lu,Ly,Lx;exact Fr.
- unfold has_word;rewrite Lu,Ly,Lx;exact Node.
- unfold heap_ptr_at;rewrite Gu,Gy,Gx;exact Hp.
Qed.

Theorem child_setup_cursor {F}(s t:state 64 F)q parent node hp:
code s=guest_table ->has_word s(strlit "cf")q ->has_word s(strlit "top")parent ->has_word s(strlit "child")node ->
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n heap_limit<=w2n q ->w2n q+48<=dimword 64 ->
evaluate(fill_push_tail,s)=(None,t) ->memory t(q+n2w 16)%w=Word(n2w 0).
Proof.
intros C Cf Top Node Hp Cap Low Room Run;destruct(child_header_installed s t q parent node Cf Top Node Run)as(u & Tail & Lu & Gu & Cu & W).
destruct(seq_done _ _ _ _ Tail)as(v & Call & Assign);destruct(assignment_state _ _ _ _ Assign)as(w & _ & ->).
change(memory v(q+n2w 16)%w=Word(n2w 0));rewrite(begin_call_cursor u v (strlit "cf")(strlit "child") q node hp);try assumption.
- rewrite W;cbn[child_header written_value];destruct(decide((q+n2w 16)%w=(q+n2w 16)%w));congruence.
- exact(eq_trans Cu C).
- unfold has_word;rewrite Lu;exact Cf.
- unfold has_word;rewrite Lu;exact Node.
- unfold heap_ptr_at;rewrite Gu;exact Hp.
Qed.
End Qzb71.

Module Qzb72.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb5c Qzb5b Qz729 Qz936 Qz8e9 Qz3c6 Qz452 Qz41a Qz1a0 Qz428 Qzc7.
Theorem indexed_finish_scratch {F}(s t:state 64 F)h hp live kinds node q:
mapped s ->has_word s(strlit "top")q ->has_word s(strlit "nd")node ->
split_path_pool s h hp live kinds ->live node ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->finish_data s q node ->
evaluate(fill_finish_call,s)=(None,t) ->forall a,w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M Top Nd Pool InN Fit Scratch Data E a Region.
destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(function_body guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Fr:has_word en(strlit "fr")q)by(unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:has_word en(strlit "node")node)by reflexivity.
assert(P:caller_finish_permission en node(word_points_to a(memory s a))).
{ apply(pool_finish_permission en h hp h live kinds node a (memory s a) Pool InN (N.le_refl _) Fit Scratch).
right;exact Region. }
exact(node_finish_frame_rule en mid node q (word_points_to a(memory s a)) rv M Fr N Data P eq_refl Run).
Qed.
End Qzb72.

Module Qzb73.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Parameters.
Import Qzb6a Qzb48 Qz8e9 Qz3c6 Qz452 Qz72f Qzb5b Qz72d Qz422 Qz428 Qz41a Qz1a0 Qz91e.
Theorem finish_borrowed_word {F}(s t:state 64 F)hp live kinds fr node a:
mapped s ->heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->live node ->
w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->~live_node_cell live kinds a ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "top")fr ->has_word s(strlit "nd")node ->finish_data s fr node ->evaluate(fill_finish_call,s)=(None,t) ->
memory t a=memory s a.
Proof.
intros M H Blocks Graph In Low Room Outside (St & Pad & _ & _ & RS & RP) Top Nd Info Run.
assert(Apart:forall n j,live n ->j<32 ->a<>(n+n2w j)%w).
{ intros n j Nn J Eq;apply Outside;exists n;split;[exact Nn|rewrite Eq,frame_slot_offset;pose proof(trie_minimum_block(kinds n));pose proof(proj1 Blocks n Nn);pose proof(w2n_lt hp);lia]. }
apply(finish_low_cell s t fr node hp a M Top Nd Info H Room);[|exact Run].
intros[E|[E|[(_ & st & pad & S & P & Over)|(c & Slot & Need & E)]]].
- exact(Apart node 8 In ltac:(lia) E).
- exact(Apart node 16 In ltac:(lia) E).
- rewrite St in S;rewrite Pad in P;injection S as <-;injection P as <-;unfold overlaps_bytes in Over;lia.
- exact(Apart c 24 (pool_digest_child s live kinds node c Graph In (proj1 Need) Slot) ltac:(lia) E).
Qed.
End Qzb73.

Module Qzb74.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Parameters.
Import alignment.
Import Qzb72 Qzb73 Qz72b Qz72a Qz936 Qz452 Qz41a Qz1a0 Qz428 Qz8e9 Qz91e Qz3c6.
Definition suspended_compact {F}(s:state 64 F)fr hp live kinds:=
saved_compact s fr hp 0 /\((n2w 0<+compact_length(memory s)fr)%w=true ->
let a:=byte_align(compact_bytes(memory s)fr)in w2n sponge_frontier<=w2n a /\~live_node_cell live kinds a).
Lemma suspended_compact_frame {F}(s t:state 64 F) fr hp next live kinds:
suspended_compact s fr hp live kinds ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->
holds(frame_snapshot(memory s)fr)(memory t) ->suspended_compact t fr next live kinds.
Proof.
intros(Saved & Safe) Grow Dom Be Snapshot;split;[exact(saved_compact_frame s t fr hp next 0 Saved Grow Dom Be Snapshot)|].
assert(F24:memory t(fr+n2w 24)%w=memory s(fr+n2w 24)%w)by(apply Snapshot;left;cbn;auto).
assert(F32:memory t(fr+n2w 32)%w=memory s(fr+n2w 32)%w)by(apply Snapshot;left;cbn;auto).
unfold compact_length,compact_bytes;rewrite F24,F32;exact Safe.
Qed.
Theorem finish_suspended_compact {F}(s t:state 64 F)h hp next live kinds node q fr:
mapped s ->has_word s(strlit "top")q ->has_word s(strlit "nd")node ->split_path_pool s h hp live kinds ->
live node ->w2n hp<=w2n heap_limit ->w2n hp<=w2n next ->w2n heap_limit<=w2n fr ->w2n fr+48<=dimword 64 ->
keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->finish_data s q node ->
suspended_compact s fr hp live kinds ->evaluate(fill_finish_call,s)=(None,t) ->suspended_compact t fr next live kinds.
Proof.
intros M Top Nd Pool In Cap Grow Low Room Lay Data Susp Run;pose proof Susp as(Saved & Safe).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
apply(suspended_compact_frame s t fr hp next live kinds Susp Grow Dom Be).
intros a [Fields|[Pos ->]].
- apply(indexed_finish_scratch s t h hp live kinds node q M Top Nd Pool In Cap Lay Data Run).
destruct Fields as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia.
- pose proof Pool as(out & dst & sec & Hp & _ & _ & _ & _ & _ & _ & _ & Blocks & Graph & _).
destruct(Safe Pos)as(Above & Disj);apply(finish_borrowed_word s t hp live kinds q node _ M Hp Blocks Graph In Above);try assumption.
destruct Saved as(buf & len & f & Buf & Len & _ & _ & Size & _).
unfold compact_length in Pos;unfold compact_bytes;rewrite Buf;rewrite Len in Pos;exact(Size Pos).
Qed.
End Qzb74.

Module Qzb75.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import alignment.
Import Parameters.
Import Qzb74 Qz72b Qz72a Qz416 Qz414 Qz411 Qz3e0 Qz44d Qzaf Qz8e9 Qz91e Qz3c6 Qz1a0.
Theorem begin_suspended_extension {F}(s t:state 64 F) fr node hp fp sp live kinds ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->
eval s begin_tag=Some(ValWord(n2w 2)) ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
trie_blocks(w2n hp)live kinds ->w2n sponge_frontier<=w2n hp ->evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
exists next,heap_ptr_at t next /\w2n hp+8<=w2n next<=w2n heap_limit /\suspended_compact t fr next live kinds.
Proof.
intros M P Ord Fr Node Tag Low High Blocks Floor Run.
destruct(initialized_compact_frontier s t fr node hp fp sp _ ret M P Ord Fr Node Tag (or_intror eq_refl) Run)as(next & Next & Adv & Cap).
assert(Base:w2n hp<=w2n heap_limit)by lia.
assert(Aligned:w2n(byte_align hp)=w2n hp).
{ destruct Ord as(_ & _ & _ & _ & _ & Al & _);apply aligned_iff in Al;change(w2n hp mod 8=0)in Al;unfold byte_align;rewrite w2n_align;change(w2n hp/8*8=w2n hp);lia. }
assert(R:w2n fr+48<=dimword 64)by(unfold scratchEnd in High;change(w2n fr+48<=18446744073709551616);lia).
assert(Apart:forall i,List.In i[24;32;40] ->byte_align hp<>(fr+n2w i)%w).
{ intros i [<-|[<-|[<-|[]]]] Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;change(w2n heap_limit)with scratchStart in Cap;lia. }
destruct(initialize_measured_node s t fr node hp (n2w 2) 0 ret M (proj1 P) Base Fr Node Tag (or_introl(conj eq_refl eq_refl)) Apart Run)
as(len & f & Buf & Len & Pay & Size & First & _).
exists next;split;[exact Next|split;[lia|split]].
- exists hp,len,f;split;[exact Buf|split;[exact Len|split;[exact Pay|split;[exact First|split;[intros;lia|exact Size]]]]].
- unfold compact_length,compact_bytes;rewrite Buf,Len;cbn[theWord];intros _;split;[lia|].
intros(n & I & Range);pose proof(proj1 Blocks n I);lia.
Qed.
End Qzb75.

Module Qzb76.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Qzb74 Qzb6d Qz452 Qz72a Qz41b Qz936 Qz8e9 Qz1a0 Qzaf Qz428 Qz44f Qz41f Qz44d Qz8b4.
Definition indexed_frame_data {F}(s:state 64 F)fr node hp live kinds:=
match kinds node with
|hashed_block=>False|leaf_block=>finish_leaf_data s fr node
|extension_block=>suspended_compact s fr hp live kinds|branch_block=>memory s(fr+n2w 40)%w=Word(n2w 0) end.
Theorem resume_indexed_frame {F}(s:state 64 F)h hp fp sp fr node live kinds:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->split_path_pool s h hp live kinds ->
indexed_node_data s h live kinds ->live node ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
indexed_frame_data s fr node hp live kinds ->finish_data s fr node.
Proof.
intros M Ap Ord Pool Typed In Layout Saved;pose proof Pool as(out & dst & sec & _ & _ & _ & _ & Work & _ & _ & _ & _ & Graph & _).
assert(Low:w2n sponge_frontier<=w2n h)by(unfold key_workspace_end in Work;pose proof(N.le_max_l(w2n sponge_frontier)(w2n out+40));lia).
pose proof(indexed_node_begin s h hp live kinds node M Pool Typed In Low (proj1(proj2 Ord)) Layout)as Input.
pose proof(proj1(Graph node In))as Tag;unfold indexed_frame_data in Saved.
destruct(kinds node)eqn:K;[contradiction|left;exact Saved| |].
all:apply ready_finish_data;exists hp,fp,sp;split;[exact Ap|split;[exact Ord|right]];
destruct Input as[(v & len & f & TL & _)|(st & pad & St & Pad & [Ext|(_ & Br)])].
all:try solve[rewrite TL in Tag;discriminate].
all:exists st,pad;split;[exact St|split;[exact Pad|]].
- left;exact(conj Ext(proj1 Saved)).
- pose proof(proj1 Br)as TB;rewrite TB in Tag;discriminate.
- destruct Ext as(c & tag & len & TE & _);rewrite TE in Tag;discriminate.
- right;exact(conj Br Saved).
Qed.
End Qzb76.

Module Qzb77.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Parameters.
Import Qzb75 Qzb76 Qzb74 Qz452 Qz99 Qz41c Qz3e0 Qz411 Qz41f Qz8e9 Qz1a0 Qzaf Qzed Qz72e Qz3f6 Qz419 Qz8a Qz414 Qz3f0.
Theorem begin_indexed_frame {F}(s t:state 64 F)fr node hp fp sp live kinds ret:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->
memory s node=Word(trie_block_tag(kinds node)) ->begin_input s node hp ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
trie_blocks(w2n hp)live kinds ->w2n sponge_frontier<=w2n hp ->
evaluate(function_body guestFn__node_rlp_begin,s)=(Some(panSem.Return ret),t) ->
exists next,heap_ptr_at t next /\w2n hp<=w2n next<=w2n heap_limit /\indexed_frame_data t fr node next live kinds.
Proof.
intros M Ap Ord Fr Node Kind Input Low High Blocks Floor Run.
assert(Tag:eval s begin_tag=Some(ValWord(trie_block_tag(kinds node)))).
{ destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & Read & _).
assert(V:v=ValWord(trie_block_tag(kinds node)))by(apply(actual_frame_value s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Kind|exact Read]).
exact(eq_trans Read(f_equal Some V)). }
destruct(walk_heap_monotone (function_body guestFn__node_rlp_begin) s t hp (Some(panSem.Return ret)) ltac:(vm_compute;reflexivity) M (proj1 Ap)(proj1(proj2 Ord)) Run Logic.I)as(next & Next & Grow).
exists next;split;[exact Next|split;[exact Grow|]];unfold indexed_frame_data;destruct(kinds node)eqn:K;cbn[trie_block_tag]in Kind,Tag.
- destruct Input as[(v & len & f & Leaf & _)|(st & pad & _ & _ & [(c & tag & len & Ext & _)|(_ & Br)])];try solve[rewrite Leaf in Kind;discriminate|rewrite Ext in Kind;discriminate];pose proof(proj1 Br)as GB;rewrite GB in Kind;discriminate.
- destruct Input as[(value & vlen & vf & Leaf & Before & Ptr & Len & Pd & Ld & First & Sep & Bound)|(st & pad & _ & _ & [(c & tag & len & Ext & _)|(_ & Br)]) ];try solve[rewrite Ext in Kind;discriminate].
+ exact(begin_installs_leaf_data s t fr node hp fp sp value vlen vf ret M Ap Ord Fr Node Tag Leaf Before Low High Ptr Len Pd Ld First Sep Bound Run).
+ pose proof(proj1 Br)as GB;rewrite GB in Kind;discriminate.
- destruct(begin_suspended_extension s t fr node hp fp sp live kinds ret M Ap Ord Fr Node Tag Low High Blocks Floor Run)as(next' & H & _ & Saved).
unfold heap_ptr_at in H;rewrite Next in H;injection H as <-;exact Saved.
- exact(proj1(initialize_branch_frame s t fr ret Fr Tag Run)).
Qed.
End Qzb77.

Module Qzb78.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.

Import Parameters.
Import Qzb77 Qzb76 Qz455 Qzc7 Qz3ed Qz40c Qz452 Qz8e9 Qzaf Qz1a0.
Theorem begin_call_indexed_frame {F}(s t:state 64 F) kf kn fr node hp fp sp live kinds:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s kf fr ->has_word s kn node ->
memory s node=Word(trie_block_tag(kinds node)) ->begin_input s node hp ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
trie_blocks(w2n hp)live kinds ->w2n sponge_frontier<=w2n hp ->
evaluate(Call(Some(None,None))(strlit "_node_rlp_begin")[Var Local kf;Var Local kn],s)=(None,t) ->
exists next,heap_ptr_at t next /\w2n hp<=w2n next<=w2n heap_limit /\indexed_frame_data t fr node next live kinds.
Proof.
intros M Ap Ord Fr Node Kind Input Low High Blocks Floor Call.
destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I)as(vs & p & ls & sh & ret & u & Args & L & Exec & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Fr,Node in Args;injection Args as <-.
rewrite(proj1 M)in L;destruct(two_word_lookup _ _ _ _ _ _ _ _ _ _ begin_lookup_fields L)as(-> & -> & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Fe:has_word en(strlit "fr")fr)by(unfold en,has_word;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ne:has_word en(strlit "node")node)by reflexivity.
assert(Ie:begin_input en node hp)by(apply(begin_input_frame s en node hp Input);intros;reflexivity).
destruct(begin_indexed_frame en u fr node hp fp sp live kinds ret M Ap Ord Fe Ne Kind Ie Low High Blocks Floor Exec)as(next & Next & Grow & Data).
exists next;split;[exact Next|split;[exact Grow|]];unfold indexed_frame_data in *;destruct(kinds node);exact Data.
Qed.
End Qzb78.

Module Qzb79.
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
Import Qzc4 Qzf Qzd Qz1e3.
Open Scope N_scope.
Import Qz128 Qz26f Qz137 Qz99 Qzb Qz1d1 Qz1e2 Qz1db Qz1d5 Qz1d0 Qz270.
Local Opaque evaluate guest_table.
Import Qz8a Qzb1 Qz22 Qz2c1.
Import Qz3b8 Qz3b9 Qz1c Qz3b7 Qz96 Qz1e Qz311 Qza1 Qza2 Qza8 Qz101 Qzed Qz209.
Import Qz2c0 Qz8b Qz12c Qz171.
Import Parameters SourceSemantics.

Import Qz343 Qz1cc Qz1cb Qz76 Qz9b Qzb0 Qz1d4 Qz3bb Qz258 ProtectedGlobal Qzed.
Import Qz3be.
Import Qz3c0 Qz3bc Qzb4 Qz9d Qz9c Qz3c1.
Import Qzd6 Qzd7 Qzb5 Qzb6 Qzbf Qzaf Qzbc Qzaa Qzc7 Qzc6.
Import Qz3c2 Qz3c3 Qzc8 Qz1d6.
Import Qz3c4.
Import Qz3c5 Qz3c7 Qz3c9.
Import Qz3ca Qz3cb.
Import Qz3cc Qz1f1 Qz3cd Qz24e Qz348.
Import Qz3ce Qz208.
Import Qz3d0.
Import Qz3d3 Qz3d1 Qzd5 Qz3b0.
Import Qz3d6 Qz3d4 Qz3d5.
Import Qz18a Qz14a.
Import Qz13b Qz1b8.
Import Qz3d8 Qz3fa.
Import Qz8e Qz400 Qz3ff Qz3fc Qz3fd Qz3fe.
Local Opaque header_width.
Import Qz402.
Import Qz403 Qz401 Qz404.
Import Qz405.
Import Qz406 Qz3e2.
Import alignment.
Import Qz407.
Import Qz408 Qz40a Qz409 Qz3d4.
Import Qz40b.
Import Qz3df Qz3e3 Qz400.
Import Qz3e6.
Import Qz3ea Qz40d Qz40e.
Import Qz40f Qz3e7 Qz3e9 Qz3ec.
Import Qz410.
Import Qz411 Qz412 Qz413.
Import Qz416 Qz41b.
Import Qzb2 Qzf2 Qz419 Qzcb Qz384 Qz41c Qz41e Qz41d Qz41a Qz3f3 Qz3f0 Qzf5 Qz3aa Qz3f4.
Import Qz40c Qz3e0 Qz3ed Qz3f1 Qz414.
Import Qz41f.
Import Qz452 Qz455.
Import Qz3ef.

Import Qzb78 Qzb76 Qzb6a Qz8e9 Qz1a0 Qz3f5 Qz45e.
Theorem child_header_resumable {F} (s t:state 64 F) q parent node hp fp live kinds:
mapped s ->arena_pointers s hp fp q ->ordered_arenas hp fp q ->has_word s(strlit "cf")q ->
has_word s(strlit "top")parent ->has_word s(strlit "child")node ->w2n q+48<=scratchEnd ->begin_input s node hp ->
trie_blocks(w2n hp)live kinds ->live node ->memory s node=Word(trie_block_tag(kinds node)) ->w2n sponge_frontier<=w2n hp ->
evaluate(fill_push_tail,s)=(None,t) ->exists next,heap_ptr_at t next /\w2n hp<=w2n next<=w2n heap_limit /\indexed_frame_data t q node next live kinds.
Proof.
intros M P O Cf Top Child Room Input Blocks In Tag Floor Run;destruct(child_header_installed s t q parent node Cf Top Child Run) as (u & Tail & L & G & C & Mem).
pose proof(evaluate_invariants _ _ _ _ Run) as (D & _ & BE & _);pose proof(evaluate_invariants _ _ _ _ Tail) as (Du & _ & Bu & _).
assert(Dom:memaddrs u=memaddrs s) by congruence.
assert(Mu:mapped u) by(split;[rewrite C;apply M|rewrite Dom;apply M]).
assert(End:w2n q+48<=dimword 64) by(unfold scratchEnd in Room;change(w2n q+48<=18446744073709551616);lia).
pose proof O as Bounds;destruct Bounds as (_ & Fit & Low & Order & _).
assert(InputU:begin_input u node hp).
{ apply(begin_input_frame s u node hp Input Dom ltac:(congruence));[intros;rewrite G;reflexivity|].
intros a Below;rewrite Mem;apply Qz3ed.header_outside;[exact End|left;lia]. }
destruct(seq_done _ _ _ _ Tail) as (v & Call & Assign).
assert(Kind:memory u node=Word(trie_block_tag(kinds node))).
{ rewrite Mem,Qz3ed.header_outside;[exact Tag|exact End|left;pose proof(proj1 Blocks node In);pose proof(trie_minimum_block(kinds node));lia]. }
destruct(begin_call_indexed_frame u v (strlit "cf")(strlit "child")q node hp fp q live kinds Mu
ltac:(unfold arena_pointers;rewrite G;exact P) O ltac:(unfold has_word;rewrite L;exact Cf) ltac:(unfold has_word;rewrite L;exact Child) Kind InputU ltac:(lia) Room Blocks Floor Call)as(next & Hp & Grow & Data).
destruct(assignment_state _ _ _ _ Assign)as(value & _ & ->);exists next;split;[exact Hp|split;[exact Grow|]].
unfold indexed_frame_data in *;destruct(kinds node);exact Data.
Qed.
Theorem root_header_resumable {F} (s t:state 64 F) fr node hp fp live kinds:
mapped s ->arena_pointers s hp fp fr ->ordered_arenas hp fp fr ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->
w2n fr+48<=scratchEnd ->begin_input s node hp ->trie_blocks(w2n hp)live kinds ->live node ->memory s node=Word(trie_block_tag(kinds node)) ->w2n sponge_frontier<=w2n hp ->
evaluate(root_setup,s)=(None,t) ->
exists next,heap_ptr_at t next /\w2n hp<=w2n next<=w2n heap_limit /\indexed_frame_data t fr node next live kinds.
Proof.
intros M P O Fr Node Room Leaf Blocks In Tag Floor Run.
destruct P as (Hp & Fp & Sp);pose proof O as Ord;destruct Ord as (_ & Fit & Low & Order & _).
destruct(seq_done _ _ _ _ Run) as (x & A & R1).
destruct(seq_done _ _ _ _ R1) as (y & B & R2).
destruct(seq_done _ _ _ _ R2) as (u & D & Call).
destruct(Qz3ed.header_store s x _ fr 0 (panLang.Const(n2w 0)) (n2w 0) Fr eq_refl A) as (Lx & Gx & Mx).
assert(Fx:has_word x(strlit "fr")fr) by(unfold has_word;rewrite Lx;exact Fr).
assert(Nx:has_word x(strlit "node")node) by(unfold has_word;rewrite Lx;exact Node).
destruct(Qz3ed.header_store x y _ fr 8 (Var Local(strlit "node")) node Fx Nx B) as (Ly & Gy & My).
assert(Fy:has_word y(strlit "fr")fr) by(unfold has_word;rewrite Ly,Lx;exact Fr).
destruct(Qz3ed.header_store y u _ fr 16 (panLang.Const(n2w 0)) (n2w 0) Fy eq_refl D) as (Lu & Gu & Mu0).
assert(Mu:mapped u) by(exact(mapped_preserved _ _ _ _ D (mapped_preserved _ _ _ _ B (mapped_preserved _ _ _ _ A M)))).
assert(G:globals u=globals s) by congruence.
assert(L:locals u=locals s) by congruence.
assert(End:w2n fr+48<=dimword 64) by(unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia).
assert(Away:forall a,w2n a+8<=w2n hp ->forall i,i<=16 ->a<>(fr+n2w i)%w).
{ intros a H i I E;apply(f_equal w2n) in E;rewrite frame_slot_offset in E by lia;lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
{ intros a H;rewrite Mu0,My,Mx;destruct(decide _) as [E|_];[exfalso;exact(Away a H 16 ltac:(lia) E)|];destruct(decide _) as [E|_];[exfalso;exact(Away a H 8 ltac:(lia) E)|];destruct(decide _) as [E|_];[exfalso;exact(Away a H 0 ltac:(lia) E)|reflexivity]. }
assert(Dom:memaddrs u=memaddrs s) by(rewrite(proj2 Mu),(proj2 M);reflexivity).
pose proof(evaluate_invariants _ _ _ _ A) as (_ & _ & Ba & _);pose proof(evaluate_invariants _ _ _ _ B) as (_ & _ & Bb & _);pose proof(evaluate_invariants _ _ _ _ D) as (_ & _ & Bd & _).
assert(Input:begin_input u node hp) by(exact(begin_input_frame s u node hp Leaf Dom ltac:(congruence) ltac:(intros;rewrite G;reflexivity) Same)).
assert(Kind:memory u node=Word(trie_block_tag(kinds node)))by(rewrite Same;[exact Tag|pose proof(proj1 Blocks node In);pose proof(trie_minimum_block(kinds node));lia]).
apply(begin_call_indexed_frame u t (strlit "fr")(strlit "node")fr node hp fp fr live kinds Mu);try assumption;
try solve[unfold arena_pointers;rewrite G;auto|unfold has_word;rewrite L;assumption|lia].
Qed.
End Qzb79.

Module Qzb7a.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f5.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qzaf Qz3f6 Qz72e Qz432 Qzed Qz1e Qz1d0 Qzb54 Qz754 Qz3f8 Qz337 Qz5cd Qz2c1 Qz3d4.
Definition fill_encoding_loop:=match fill_loop_tail with Seq p _=>p|_=>panLang.Skip end.
Import Qz452.
Import Qzb71 Qzb79 Qzb76 Qz8e9 Qz45e Qz1a0.
Theorem resumable_root_body_walk {F}(s t:state 64 F)fr node hp fp live kinds ret:
mapped s ->arena_pointers s hp fp fr ->ordered_arenas hp fp fr ->begin_input s node hp ->has_word s(strlit "fr")fr ->has_word s(strlit "node")node ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord fr) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->scratchStart<=w2n fr ->w2n fr+48<=scratchEnd ->
trie_blocks(w2n hp)live kinds ->live node ->memory s node=Word(trie_block_tag(kinds node)) ->w2n sponge_frontier<=w2n hp ->
evaluate(root_body,s)=(Some(panSem.Return ret),t) ->
exists entry post next,reached root_body s fill_encoding_loop entry /\evaluate(fill_encoding_loop,entry)=(None,post) /\packed_walk entry fr[fr] /\
heap_ptr_at entry next /\indexed_frame_data entry fr node next live kinds /\memory entry(fr+n2w 16)%w=Word(n2w 0) /\memory entry(fr+n2w 8)%w=Word node /\(forall a,w2n a+8<=w2n hp ->memory entry a=memory s a) /\memory t=memory post /\(mapped s ->guest_arenas s ->guest_arenas entry /\allocated_through(w2n hp)(globals entry)).
Proof.
intros M ArenaPtr Ordered Input Fr Node Sp Hp Fit Low Room Blocks In Tag Floor Run;pose proof(proj1 M)as C.
destruct(return_after_store _ _ _ _ _ _ Run) as (x & A & R1).
destruct(return_after_store _ _ _ _ _ _ R1) as (y & B & R2).
destruct(return_after_store _ _ _ _ _ _ R2) as (u & D & R3).
lazymatch type of R3 with evaluate(Seq ?p _,_)=_ =>
destruct(seq_return_after p _ _ _ _ (fun a b v R=>ordinary_or_raise_sound p eq_refl a b (Some(panSem.Return v)) R) R3) as (z & Call & Rest) end.
assert(Setup:evaluate(root_setup,s)=(None,z)).
{ eapply normal_sequence;[exact A|eapply normal_sequence;[exact B|eapply normal_sequence;[exact D|exact Call]]]. }
destruct(packed_root_entry _ _ _ _ _ C Fr Node Sp Hp Fit Low Room Setup) as (Stack & Child & LocalFr).
lazymatch type of Rest with evaluate(?decl,_)=_=>assert(Site:reached root_body s decl z)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;exact A]|apply seq_right_run;exact B]|apply seq_right_run;exact D]|apply seq_right_run;exact Call])end.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site Rest)as(v & last & Read & _ & Hit & Body & ->).
change(FLOOKUP(locals z)(strlit "fr")=Some v)in Read;rewrite LocalFr in Read;injection Read as <-.
set(head:=set_var top_key(ValWord fr)z)in *.
change(evaluate(Seq fill_encoding_loop (Seq(release_call(strlit "scratch_release")(Var Local(strlit "mark")))(panLang.Return(panLang.Const(n2w 0)))),head)=(Some(panSem.Return ret),last))in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(fill_encoding_loop,head))as[[r|]post]eqn:Walk.
{ injection Body as -> _;pose proof(byte_flow_sound fill_encoding_loop eq_refl _ _ _ Walk)as Bad;contradiction. }
destruct(returning_sequence (release_call(strlit "scratch_release")(Var Local(strlit "mark"))) _ post last ret eq_refl Body)as(fin & Release & End).
assert(Cp:code post=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Walk);change(code z=guest_table);rewrite(evaluate_code_invariant _ _ _ _ Setup);exact C).
destruct(release_call_effect _ _ _ post fin scratch_release_decl Cp Release)as(mark & _ & _ & Mem & _).
destruct(encoding_return fin last (panLang.Const(n2w 0))(n2w 0)ret eq_refl End)as(-> & ->).
destruct(root_header_resumable s z fr node hp fp live kinds M ArenaPtr Ordered Fr Node Room Input Blocks In Tag Floor Setup)as(next & Next & Grow & Data).
assert(Cur:memory head(fr+n2w 16)%w=Word(n2w 0))by(exact(root_setup_cursor s z fr node hp C Fr Node Hp Fit Low ltac:(unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia) Setup)).
assert(HD:indexed_frame_data head fr node next live kinds)by(unfold indexed_frame_data in *;destruct(kinds node);exact Data).
exists head,post,next;split;[eapply reached_child;[exact Hit|apply seq_left_run]|split;[exact Walk|split;[exact Stack|split;[exact Next|split;[exact HD|split;[exact Cur|split;[exact Child|split;[|split;[exact Mem|]]]]]]]]].
- exact(root_setup_preserves_older s z fr node hp C Fr Node Hp Fit ltac:(change(2952790016<=w2n fr)in Low;change(w2n hp<=2952790016)in Fit;lia) ltac:(pose proof(w2n_lt hp);unfold scratchEnd in Room;change(w2n fr+48<=18446744073709551616);lia) Setup).
- intros Map Arena;split;[exact(root_setup_keeps_arenas s z None Map Arena Setup Logic.I)|].
exists next;exact(conj Next Grow).
Qed.
End Qzb7a.

Module Qzb7b.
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
Import Qz3ef ProtectedGlobal Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f5.
Local Lemma normal_sequence {F} a b (s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import Qz1d0 Qzb54 Qz754 Qz3f8 Qz337 Qz5cd Qz2c1 Qz3d4.
Import Qz3f6 Qz25d Qz432 Qz1e Qz1e3 Qzb55 Qzaf Qz61d Qz15.
Import Qz452 Qz455 Qzb68.
Import Qzb7a Qzb76 Qz1a0 Qz8e9 Qz45e.
Theorem returning_resumable_fill_walk {F}(origin:prog 64)(start s t:state 64 F)node hp live kinds ret:
begin_input s node hp ->mapped s ->guest_arenas s ->heap_ptr_at s hp ->has_word s(strlit "node")node ->
trie_blocks(w2n hp)live kinds ->live node ->memory s node=Word(trie_block_tag(kinds node)) ->w2n sponge_frontier<=w2n hp ->
reached origin start(function_body guestFn__node_rlp_fill)s ->
evaluate(function_body guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->
exists fr head post next,reached origin start fill_encoding_loop head /\evaluate(fill_encoding_loop,head)=(None,post) /\
packed_walk head fr[fr] /\heap_ptr_at head next /\indexed_frame_data head fr node next live kinds /\memory head(fr+n2w 16)%w=Word(n2w 0) /\memory head(fr+n2w 8)%w=Word node /\
(forall a,w2n a+8<=w2n hp ->memory head a=memory s a) /\memory t=memory post /\guest_arenas head /\allocated_through(w2n hp)(globals head).
Proof.
intros Input M Arena;pose proof(proj1 M)as C;pose proof Arena as (orig & fp & sp & (Hp & Fp & Sp) & _ & Fit & Low & Order & High & _);intros H Node Blocks In Tag Floor At E.
unfold heap_ptr_at in H;rewrite H in Hp;injection Hp as <-.
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ At E)as(vs & p & ls & sh & rv & u & fin & [= <-] & L & _ & Mark & _ & Site & Tail & ->).
rewrite C in L;destruct(mark_result _ _ _ s u sp rv L Sp Mark)as[-> ->].
destruct(tail_binding_view _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs & pc & locals0 & rt & v & z & fin' & [= <-] & Look & _ & Alloc & _ & Init & Run & ->).
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code s) in Look;rewrite C,scratch_lookup_sized in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
pose proof(evaluate_code_invariant _ _ _ _ Alloc) as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dom.
lazymatch type of Alloc with evaluate(_,?st)=_=>assert(Az:guest_arenas z)by(exact(scratch_preserves_arenas st z (n2w 48) v Arena C eq_refl Alloc))end.
pose proof(evaluate_invariants _ _ _ _ Alloc)as(_ & _ & Be & _).
apply(scratch_sized_return (n2w 48) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p0 & low & Gp & Gf & Above & Room & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord p0)) in Gp;rewrite Sp in Gp;injection Gp as <-.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low)) in Gf;rewrite Fp in Gf;injection Gf as <-.
set(q:=scratch_base(n2w 48)sp) in *;specialize(Room Order);change(w2n q+48<=w2n sp) in Room.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Q:has_word entry(strlit "fr")q /\has_word entry(strlit "node")node).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(S:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord q)).
{ change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord q));rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(H0:FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord hp)).
{ change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,FLOOKUP_UPDATE;exact H. }
assert(Me:mapped entry)by(split;[exact(eq_trans Cz C)|exact(eq_trans Dom(proj2 M))]).
assert(Ie:begin_input entry node hp).
{ apply(begin_input_frame s entry node hp Input Dom Be).
- intros key [<-|[<-|[]]];change(globals entry)with(globals z);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- intros a _;exact(f_equal(fun m=>m a)Mem). }
assert(Ae:guest_arenas entry)by(exact Az);destruct Ae as(hp' & fp' & sp' & (Ap & Af & As) & Ordered).
unfold heap_ptr_at in H0;rewrite H0 in Ap;injection Ap as <-;rewrite S in As;injection As as <-.
assert(TagE:memory entry node=Word(trie_block_tag(kinds node)))by(change(memory z node=Word(trie_block_tag(kinds node)));rewrite Mem;exact Tag).
destruct(resumable_root_body_walk entry fin' q node hp fp' live kinds ret Me (conj H0(conj Af S)) Ordered Ie(proj1 Q)(proj2 Q) S H0 Fit ltac:(lia) ltac:(lia) Blocks In TagE Floor Run)
as(head & post & next & Hit & Walk & Packed & Next & Data & Cur & Child & Older & Exit & Layout).
exists q,head,post,next;split;[exact(reached_trans _ _ _ _ _ _ Init Hit)|split;[exact Walk|split;[exact Packed|split;[exact Next|split;[exact Data|split;[exact Cur|split;[exact Child|split;[|split;[exact Exit|exact(Layout Me Az)]]]]]]]]].
intros a Small;rewrite Older by exact Small;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End Qzb7b.

Module Qzb7c.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Parameters.
Import Qzb6a Qzb48 Qzb6e Qz8e9 Qz3c6 Qz452 Qz72f Qz724 Qzb5b Qz72d Qz422 Qz428 Qz41a Qz1a0.
Lemma block_addresses_distinct hp live kinds n m i j:trie_blocks(w2n(hp:word64))live kinds ->live n ->live m ->
i+8<=trie_block_bytes(kinds n) ->j+8<=trie_block_bytes(kinds m) ->(n<>m \/i<>j) ->(n+n2w i)%w<>(m+n2w j)%w.
Proof.
intros(Fit & Sep) Nn Mm I J D Eq;pose proof(Fit n Nn);pose proof(Fit m Mm);pose proof(w2n_lt hp);
apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;destruct(decide(n=m))as[->|Ne];[intuition lia|destruct(Sep n m Nn Mm Ne);lia].
Qed.
Theorem indexed_finish_cell {F}(s t:state 64 F) hp live kinds fr node n off:
mapped s ->heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
(forall c,live c ->w2n sponge_frontier<=w2n c) ->live node ->live n ->off+8<=trie_block_bytes(kinds n) ->
(node<>n \/(off<>8 /\off<>16)) ->off<>24 ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "top")fr ->has_word s(strlit "nd")node ->finish_data s fr node ->evaluate(fill_finish_call,s)=(None,t) ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w.
Proof.
intros M H Blocks Graph High In Nn Fit Other NC (S & P & _ & _ & RS & RP) Top Nd Info Run.
pose proof(proj1 Blocks n Nn)as R;pose proof(w2n_lt hp)as Dim;pose proof(trie_minimum_block(kinds node))as Min.
assert(Addr:w2n(n+n2w off)%w=w2n n+off)by(apply frame_slot_offset;lia).
apply(finish_low_cell s t fr node hp (n+n2w off)%w M Top Nd Info H ltac:(lia));[|exact Run].
intros[E|[E|[(_ & st & pad & S' & P' & Over)|(ch & Link & Need & E)]]].
- exact(block_addresses_distinct hp live kinds n node off 8 Blocks Nn In Fit ltac:(lia) ltac:(intuition congruence) E).
- exact(block_addresses_distinct hp live kinds n node off 16 Blocks Nn In Fit ltac:(lia) ltac:(intuition congruence) E).
- rewrite S in S';rewrite P in P';injection S' as <-;injection P' as <-;pose proof(High n Nn);unfold overlaps_bytes in Over;lia.
- pose proof(pool_digest_child s live kinds node ch Graph In (proj1 Need) Link)as Ic.
pose proof(trie_minimum_block(kinds ch));exact(block_addresses_distinct hp live kinds n ch off 24 Blocks Nn Ic Fit ltac:(lia) (or_intror NC) E).
Qed.
End Qzb7c.

Module Qzb7d.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import alignment.
Import Parameters.
Import Qzb7c Qzb73 Qzb6a Qz8e9 Qz3c6 Qz452 Qz428 Qz41a Qz1a0 Qz91e Qz923 Qz891 Qz8aa Qz91d.
Theorem finish_indexed_paths {F}(s t:state 64 F)(h hp next:word64) live kinds fr node:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n(next:word64) ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
w2n sponge_frontier<=w2n h ->(forall n,live n ->w2n h+16<=w2n n) ->live node ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "top")fr ->has_word s(strlit "nd")node ->finish_data s fr node ->evaluate(fill_finish_call,s)=(None,t) ->
separated_graph_paths s(w2n hp)live kinds ->path_cells_above s(w2n h+16)live kinds ->
separated_graph_paths t(w2n next)live kinds /\path_cells_above t(w2n h+16)live kinds.
Proof.
intros M H Al Grow Blocks Graph Low High In Layout Top Nd Data Run Paths Above.
assert(L:forall n,live n ->w2n sponge_frontier<=w2n n)by(intros n I;pose proof(High n I);lia).
assert(Header:forall n,live n ->path_block(kinds n) ->forall off,off=32 \/off=40 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n I K off O;assert(Size:48<=trie_block_bytes(kinds n))by(destruct K as[->| ->];cbn[trie_block_bytes];lia).
exact(indexed_finish_cell s t hp live kinds fr node n off M H Blocks Graph L In I ltac:(lia) ltac:(right;lia) ltac:(lia) Layout Top Nd Data Run). }
split.
- intros n I K;destruct(Paths n I K)as(key & len & Ptr & Len & V & Disj).
exists key,len;rewrite !Header by(assumption || auto);split;[exact Ptr|split;[exact Len|split;[|exact Disj]]].
destruct V as[Z|Slice];[left;exact Z|right].
assert(Same:forall a,nibble_cells key(w2n len)a ->memory t a=memory s a).
{ intros a Cell;pose proof(Above n I K key len Ptr Len a Cell)as Base.
pose proof(nibble_cells_below key len(w2n hp)a (proj1 Slice)(w2n_lt hp) Cell)as Below.
assert(Aligned:aligned 3 a)by(destruct Cell as(j & _ & ->);unfold byte_align;apply aligned_align).
apply aligned_iff in Al,Aligned;change(w2n hp mod 8=0)in Al;change(w2n a mod 8=0)in Aligned.
exact(finish_borrowed_word s t hp live kinds fr node a M H Blocks Graph In ltac:(lia) ltac:(lia) (Disj a Cell) Layout Top Nd Data Run). }
assert(St:nibble_slice t key len(w2n hp)).
{ apply(frame_key_slice s t fill_finish_call None key len(w2n hp)(fun a=>memory t a<>memory s a) Run Slice);[intros a NN;apply NNPP;exact NN|intros a C NE;exact(NE(Same a C))]. }
destruct St as(B & Bytes);split;[lia|exact Bytes].
- intros n I K key len Ptr Len;rewrite Header in Ptr,Len by(assumption || auto);exact(Above n I K key len Ptr Len).
Qed.
End Qzb7d.

Module Qzb7e.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Parameters.
Import Qzb7c Qzb6a Qzb6d Qzb48 Qzb6e Qz8e9 Qz3c6 Qz452 Qz724 Qz41a Qz1a0 Qz428 Qz44f Qz434 Qz936.
Theorem finish_indexed_structure {F}(s t:state 64 F)hp live kinds fr node:
mapped s ->heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
(forall c,live c ->w2n sponge_frontier<=w2n c) ->live node ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "top")fr ->has_word s(strlit "nd")node ->finish_data s fr node ->evaluate(fill_finish_call,s)=(None,t) ->
holds(trie_graph_assertion kinds live)(memory t) /\(proper_index_edges s live kinds ->proper_index_edges t live kinds).
Proof.
intros M H Blocks Graph High In Layout Top Nd Data Run.
assert(Field:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->off<>8 ->off<>16 ->off<>24 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off Nn Fit O8 O16 O24;exact(indexed_finish_cell s t hp live kinds fr node n off M H Blocks Graph High In Nn Fit (or_intror(conj O8 O16)) O24 Layout Top Nd Data Run). }
assert(Frame:forall a,structural_cell kinds live a ->memory t a=memory s a).
{ intros a(n & Nn & [->|Edges]).
- pose proof(Field n 0 Nn ltac:(pose proof(trie_minimum_block(kinds n));lia) ltac:(lia) ltac:(lia) ltac:(lia))as W;rewrite(proj1 WORD_ADD_0)in W;exact W.
- destruct(kinds n)eqn:K in Edges;try contradiction.
+ subst a;exact(Field n 48 Nn ltac:(rewrite K;cbn[trie_block_bytes];lia) ltac:(lia) ltac:(lia) ltac:(lia)).
+ destruct Edges as(i & I & ->);exact(Field n (32+i*8) Nn ltac:(rewrite K;cbn[trie_block_bytes];lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
split;[apply(holds_local _ (memory s)(memory t));assumption|].
intros Proper n Nn;pose proof(Proper n Nn)as E;destruct(kinds n)eqn:K;try exact E.
- rewrite Frame;[exact E|exists n;split;[exact Nn|right;rewrite K;reflexivity]].
- intros i I;unfold slot_at;rewrite Frame;[exact(E i I)|exists n;split;[exact Nn|right;rewrite K;exists i;auto]].
Qed.
End Qzb7e.

Module Qzb7f.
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
Import Qzc4 Qz1e3.
Import Qzf Qzd Qzb Qz2c1 Qz1e Qzd5 Qz3d9 Qz3dd Qza2c Qz3d4 Qz3d3 Qzb0 Qz2c6 Qz96 Qz1d5 Qzb1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzb3e Qzb3d Qzb46 Qzb42 Qzb45 Qz45e Qz12c Qz2c0 Qz8b Qz11 Qz22 Qz9b.
Import Qzb47 Qz6a6 Qz5cd Qz8e.
Import Parameters.
Import Qzb7c Qzb6a Qzb48 Qzb6e Qz8e9 Qz3c6 Qz452 Qz724 Qz428 Qz41a Qz1a0.
Theorem finish_indexed_value_cache {F}(s t:state 64 F)h hp live kinds fr node:
mapped s ->heap_ptr_at s hp ->trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
(forall c,live c ->w2n sponge_frontier<=w2n c) ->live node ->keccak_scratch_layout s sponge_state_address sponge_pad_address sponge_frontier ->
has_word s(strlit "top")fr ->has_word s(strlit "nd")node ->finish_data s fr node ->
holds(trie_value_assertion h kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->evaluate(fill_finish_call,s)=(None,t) ->
holds(trie_value_assertion h kinds live)(memory t) /\holds(indexed_cache_nodes live)(memory t).
Proof.
intros M H Blocks Graph High In Layout Top Nd Data Values Cache Run.
split.
- apply(holds_local _ (memory s)(memory t));[|exact Values].
intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & Nn & -> & Fit & K).
apply(indexed_finish_cell s t hp live kinds fr node n off M H Blocks Graph High In Nn Fit);try assumption;destruct K as[[_ L]|[_ L]];intuition lia.
- intros n Nn;destruct(Cache n Nn)as(Al & Dom & Old);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=node))as[->|Ne].
+ destruct(finish_call_packet s t fr node M Top Nd Data Run)as(buf & bytes & _ & Room & _ & Len & _).
rewrite Len;change(w2n(n2w bytes:word64)<=heapEnd);change(w2n heap_limit)with 2952790016 in Room;rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;lia|change(dimword 64)with 18446744073709551616;lia].
+ pose proof(trie_minimum_block(kinds n))as Size.
rewrite(indexed_finish_cell s t hp live kinds fr node n 16 M H Blocks Graph High In Nn ltac:(lia) (or_introl(not_eq_sym Ne)) ltac:(lia) Layout Top Nd Data Run);exact Old.
Qed.
End Qzb7f.
