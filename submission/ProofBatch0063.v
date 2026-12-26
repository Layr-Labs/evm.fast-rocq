From Candidate Require Import ProofBatch0000 ProofBatch0021 ProofBatch0004 ProofBatch0046 ProofBatch0054 ProofBatch0028 ProofBatch0007 ProofBatch0002 ProofBatch0006 ProofBatch0018 ProofBatch0013 ProofBatch0014 ProofBatch0003 ProofBatch0053 ProofBatch0023 ProofBatch0011 ProofBatch0055 ProofBatch0056 ProofBatch0022 ProofBatch0036 ProofBatch0034 ProofBatch0035 ProofBatch0024 ProofBatch0008 ProofBatch0012 ProofBatch0057 ProofBatch0037 ProofBatch0041 ProofBatch0005 ProofBatch0062 ProofBatch0043 ProofBatch0009 ProofBatch0025 ProofBatch0038 ProofBatch0052 ProofBatch0047 ProofBatch0039 ProofBatch0049 ProofBatch0029 ProofBatch0032 ProofBatch0040 ProofBatch0001 ProofBatch0033 ProofBatch0045 ProofBatch0042 ProofBatch0050 ProofBatch0051 ProofBatch0020 ProofBatch0044 ProofBatch0048 ProofBatch0010 ProofBatch0026 ProofBatch0031 ProofBatch0061 ProofBatch0060 ProofBatch0019 ProofBatch0059 ProofBatch0058 ProofBatch0030 ProofBatch0027 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz1200.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.


Import Qzf23 Qzf1e Qzdea Qzf1b Qzd6c Qzefc Qzf0a.
Import Qz1192 Qz11f8 Qz1193 Qz11d3 Qz11a3 Qz843.
Theorem immediate_suffix_indexed {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(immediate_suffix,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Arg Size Live Run Good;pose proof Live as((V & C & B & Stack) & Ix).
pose proof Ix as((G & Cache & Idx) & Handles).
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
assert(Buf:exists (x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")nbytes /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(r,last) /\memory_globals t=memory_globals last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_allocated_order s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_alloc_exception_order s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Nbytes & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\unchanged_around_bytes x u(w2n hp)(w2n nbytes) /\evaluate(immediate_push_end,u)=(r,z) /\memory_globals last=memory_globals z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(immediate_buffer_return_order x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(immediate_buffer_exception_order x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt heap_limit);lia) Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->gas_cell u ev i=gas_cell s ev i).
{ intros i I;unfold gas_cell;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);change(w2n heap_limit)with scratchStart in Fit;lia. }
assert(Lu:indexed_stack_state u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ split.
{ split;[unfold active_child;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
assert(W:forall addr,w2n addr+8<=w2n hp ->memory u addr=memory s addr)by(intros;rewrite Outside by(left;assumption);now rewrite Mem).
assert(Key:lookup_key s bs tx heap_limit)by(left;split;[apply N.le_refl|change(2952790016+20<=18446744073709551616);lia]).
split;[exact(proj1(lookup_heap_frame s u bs pl rows n bo arr tx log builder msg fence first hp heap_limit (proj1 Ix) Key Hp Gl ltac:(now rewrite(proj2 Mu),(proj2 M)) ltac:(congruence) W))|].
pose proof G as(h & _ & _ & _ & H & _ & _ & _ & _ & _ & Top & Fin & _);unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
assert(Slots:forall j,j+8<=176 ->load_table(memory u)msg j=load_table(memory s)msg j)by(intros j Off;unfold load_table;rewrite W;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]).
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles. }
pose proof(indexed_stack_phrase_flow immediate_push_end u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as Lz.
apply(indexed_stack_same_data z t ev rec bs pl rows n bo arr tx log builder msg fence first (eq_trans End Last));[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End Qz1200.

Module Qz1201.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.
Import Qz7 Qz126 Qz710 Qz711 Qz71a.
Definition push_charge n:=panLang.Call (Some(None,None)) (strlit "charge_gas") [Const (immediate_price n)].
Import Qzf23 Qzf29 Qzf05.
Import Qz1200 Qz11f8.
Lemma immediate_body_indexed {F}(s t:state 64 F)ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->has_word s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(function_body guestFn_op_push,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Arg Size Live Run Good;rewrite(immediate_charge_selected s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)immediate_suffix,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(indexed_stack_phrase_flow (push_charge nbytes) s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked nbytes) M Fr Live E Good).
- pose proof(indexed_stack_phrase_flow (push_charge nbytes) s u ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first (push_charge_checked nbytes) M Fr Live E Logic.I)as Lu.
assert(A:has_word u(strlit "nbytes")nbytes)by(unfold has_word;rewrite(discard_call_locals s u _ _ E);exact Arg).
exact(immediate_suffix_indexed u t ev rec nbytes r bs pl rows n bo arr tx log builder msg fence first (mapped_preserved _ _ _ _ E M) Fr A Size Lu Run Good).
Qed.
Theorem immediate_dispatch_indexed {F} b (s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
95<=b<=127 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Range O M Fr Live Run Good;pose proof(push_byte_route b Range)as L.
unfold routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:has_word en(strlit "nbytes")(n2w(b-95)))by(unfold has_word,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(function_body guestFn_op_push,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(push_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(push_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(immediate_body_indexed en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first M Fr A Size (indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Body G)as Lu.
apply(indexed_stack_same_data u t ev rec bs pl rows n bo arr tx log builder msg fence first End);[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
End Qz1201.

Module Qz1202.
Import Qz334.
Import Qze77.
Import Qzd6b.
Import Qz9df Qz2a3 Qz5f5.
Import Qze70 Qzced.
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
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze78 Qzd5c Qzd46 Qzce6 Qzce4 Qzcdb.
Import Qz4b9 Qz9e0 Qz9e1 Qzdc9.

Import Qze7d Qzdd4 Qze7a Qzdfe Qzdd5 Qze7f.
Import Qze89.
Import Qz2a3.
Import Qzec7 Qzec9 Qzeca Qzec8 Qz322 Qzd95 Qzaf0 Qzd8e Qzed1 Qz183.
Import Qz2e4 Qz2d9 Qze5 Qzd8c Qz2da Qz4ab Qz2b2 Qz1c1 Qzde9 Qz2f5 Qzd8a.
Import Qzf1c Qzd6c Qzefc Qzf0a.
Import Qzf1e Qze5f.
Import Qz11d3 Qz11f6.
Lemma exception_lookup_handles {F}(s t:state 64 F)ev rec err rv bs pl rows n bo arr tx log builder msg fence first:
mapped s ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
empty_word s ->active_child s ev ->frame_record ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->has_word s(strlit "err")err ->
evaluate(exception_fn,s)=(Some(panSem.Return rv),t) ->lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Empty Ev Fr Cur Low Gap Err Run.
assert(Cells:handler_frame_cells ev)by(apply constructor_cells;rewrite <-(proj2 M);apply(scalar_frame_access s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,handler_outside ev rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(mapped_handler_cell s t ev rec err rv addr (memory s addr) M Empty (conj Ev(conj Cur eq_refl)) Gap Cells Away Err Run)))).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
all: pose proof(proj1 Fr)as Base;pose proof(proj1(proj2 Fr))as End;change(w2n ev+280<=2965299200)in End.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(run_keeps_key k helpers _ (exception_fn,s)(proj1 M) _ _ _ Run);destruct Member as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros addr H;apply Keep;split;[intros i I E;apply(f_equal w2n)in E;assert(i<=192)by(repeat destruct I as[<-|I];try contradiction;lia);rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
End Qz1202.

Module Qz1203.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzef8.
Import Qzf1e Qzf24 Qzf23 Qzef9.
Import Qz11f8 Qz1202.
Theorem indexed_handler_frame_call {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->indexed_stack_state z ev rec bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fetch M Fr Low Gap G Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(indexed_stack_transfer z (set_locals (locals s) z) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl (Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(indexed_stack_transfer z entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Pre)as((Ez & Cz & Bz & Sz) & Gz).
destruct(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et & Ct & Bt & St).
apply(indexed_stack_transfer u t ev rec bs pl rows n bo arr tx log builder msg fence first End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(exception_lookup_handles entry u ev rec err v bs pl rows n bo arr tx log builder msg fence first Mz Gz Bz Ez Fr Cz Low Gap Arg Body).
Qed.
Theorem stack_frame_lookup_handles {F}(s t:state 64 F)ev rec op fuel bs pl rows n bo arr tx log builder msg fence first:
opcode_effect_check stack_effect fuel op=true ->eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Check Fetch M Fr Low Gap L Call;apply(indexed_handler_frame_call s t ev rec op bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap L);[|exact Call].
intros z r Run Flow;unfold opcode_effect_check in Check;destruct(dispatch_route op dispatcher)as[[cost [leaf|]]|]eqn:Path;try discriminate Check.
destruct(dispatch_route_sound _ _ _ Path (dispatch_entry s op) eq_refl)as(_ & Eq & _);rewrite Eq in Run.
eapply(indexed_stack_phrase_flow leaf (dispatch_entry s op) z ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Check M Fr (indexed_stack_transfer s (dispatch_entry s op) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl L) Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End Qz1203.

Module Qz1204.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.
Import Qz7 Qz126 Qz710 Qz711 Qz71a.
Import Qzf06 Qzf07 Qzf08.
Import Qzf23 Qzf25 Qzf28 Qzf2a Qzf2b.
Import Qz11ff Qz1201 Qz1203 Qz11f8.
Theorem swap_dispatch_indexed {F} b (s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
144<=b<=159 ->has_word s(strlit "op")(n2w b) ->mapped s ->frame_record ev ->
indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(dispatcher,s)=(r,t) ->finish_or_error r ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Range O M Fr Live Run Good;pose proof(swap_byte_route b Range)as L.
unfold Qzf07.routed_leaf in L;destruct(dispatch_route _ _)as[[cost [leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(dispatch_route_sound _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(swap_locals(n2w(b-143)))(dec_clock s)).
assert(A:has_word en(strlit "item")(n2w(b-143)))by(unfold has_word,en,swap_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(function_body guestFn_op_swap,en)=(result,u) /\finish_or_error result /\memory_globals t=memory_globals u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(swap_leaf_returns b s t v Range (proj1 M) O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(swap_leaf_exception b s t ex Range (proj1 M) O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
pose proof(op_swap_indexed en u ev rec _ result bs pl rows n bo arr tx log builder msg fence first M Fr A (indexed_stack_transfer s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Body G)as Lu.
apply(indexed_stack_same_data u t ev rec bs pl rows n bo arr tx log builder msg fence first End);[rewrite(proj2(mapped_preserved _ _ _ _ Run M)),(proj2(mapped_preserved _ _ _ _ Body M));reflexivity|exact(eq_trans(evaluated_byte_order _ _ _ _ Run)(eq_sym(evaluated_byte_order _ _ _ _ Body)))|exact Lu].
Qed.
Theorem indexed_byte_frame {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:
swap_byte_check b=true ->eval s frame_opcode_fetch=Some(ValWord(n2w b)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Test Fetch M Fr Low Gap Live Call;unfold swap_byte_check,placed_byte_check in Test;apply Bool.orb_true_iff in Test as[Sw|Rest].
- apply Bool.andb_true_iff in Sw as(A & B);apply N.leb_le in A,B.
apply(indexed_handler_frame_call s t ev rec (n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(swap_dispatch_indexed b (dispatch_entry s(n2w b)) z ev rec r bs pl rows n bo arr tx log builder msg fence first (conj A B) eq_refl M Fr (indexed_stack_transfer s (dispatch_entry s(n2w b)) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Run Good).
- apply Bool.orb_true_iff in Rest as[Imm|Static];[|exact(stack_frame_lookup_handles s t ev rec _ 3 bs pl rows n bo arr tx log builder msg fence first Static Fetch M Fr Low Gap Live Call)].
apply Bool.andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
apply(indexed_handler_frame_call s t ev rec (n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;exact(immediate_dispatch_indexed b (dispatch_entry s(n2w b)) z ev rec r bs pl rows n bo arr tx log builder msg fence first (conj A B) eq_refl M Fr (indexed_stack_transfer s (dispatch_entry s(n2w b)) ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live) Run Good).
Qed.
End Qz1204.

Module Qz1205.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedf Qzedb Qzedd.
Local Opaque guest_table guestAst evaluate dispatcher.
Import Qzf00.
Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qz1ad Qza4 Qzf03 Qz64 Qz50e.
Import Qz7 Qz126 Qz710 Qz711 Qz71a.
Import Qzf06 Qzf07 Qzf08.
Import Qzf23 Qzf25 Qzf28 Qzf2a Qzf2b.
Import Qzedc Qzf37.
Import Qz1204 Qz1203 Qz11f8.
Definition indexed_opcode_case {F}(s:state 64 F)(op:word 8):=
swap_byte_check(w2n op)=true \/(pop_opcode(w2w op)=true /\eval s(gas_load(strlit "ev")16)=Some(ValWord(n2w 0))).
Theorem indexed_case_frame {F}(s t:state 64 F)ev rec (op:word 8) bs pl rows n bo arr tx log builder msg fence first:
indexed_opcode_case s op ->eval s frame_opcode_fetch=Some(ValWord(w2w op)) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(frame_dispatch_call,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros [Static|(Pop & Empty)] Fetch M Fr Low Gap Live Call;[exact(indexed_byte_frame s t ev rec (w2n op) bs pl rows n bo arr tx log builder msg fence first Static Fetch M Fr Low Gap Live Call)|].
apply(indexed_handler_frame_call s t ev rec (w2w op)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=dispatch_entry s(w2w op))in *.
pose proof(proj2(empty_pop_dispatch en z (w2w op) r Pop eq_refl (proj1 M) Empty Run))as Eq.
exact(indexed_stack_transfer s z ev rec bs pl rows n bo arr tx log builder msg fence first Eq Live).
Qed.
End Qz1205.

Module Qz1206.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qz455 Qzf3f Qz1a3 Qzf40.
Import Qz334.
Import Qze77.
Import Qzd6b.
Import Qz9df Qz5f5.
Import Qze70.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qzb34 Qzb1e.
Import Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qz1 Qz63 Qz7f Qz46 Qz9e6 Qz436 Qz9e5.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76 Qzc77.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd4b.
Import Qzd5d Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze78 Qzd5c Qzd46 Qzce6 Qzce4 Qzcdb.
Import Qz4b9 Qz9e0 Qz9e1 Qzdc9.

Import Qze7d Qzdd4 Qze7a Qzdfe Qzdd5 Qze7f.
Import Qze89.
Import Qz2a3 Qzd8a.
Import Qz25f Qz456 Qz1b Qz250 Qz251 Qzdb Qz1c5 Qz1c2 Qz44c Qzf3a Qz453 Qz454 Qz2c3 Qzde9.
Import Qz2f5 Qz51 ProtectedGlobal Qzf1e Qzf23 Qzd6c.
Import Qz11da Qz11d3 Qz11f6.
Lemma root_finish_indexed {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped s ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->evaluate(root_finish,s)=(None,t) ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M G Run;pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k (fun _=>false)root_finish=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(run_keeps_key k (fun _=>false) _ (root_finish,s)(proj1 M) Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
apply(lookup_handles_heap_words s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros k [<-|[<-|[<-|[]]]];apply Keys;reflexivity.
- intros;now rewrite(root_restore_memory _ _ Run).
Qed.
Theorem framed_root_indexed_stops {F}(mid fin:state 64 F) bs pl rows n bo arr tx log builder msg fence first:
mapped mid ->lookup_handles mid bs pl rows n bo arr tx log builder msg fence first ->
has_word mid(strlit "done")(n2w 1) ->(forall ep,evaluate(Qz455.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid) ->
eval mid kind_test=Some(ValWord(n2w 1)) ->evaluate(frame_finish_select,mid)=(None,fin) ->
lookup_handles fin bs pl rows n bo arr tx log builder msg fence first /\has_word fin(strlit "go")(n2w 0).
Proof.
intros M G Done Preserve Kind Finish.
change(evaluate(If finish_condition finish_when_done panLang.Skip,mid)=(None,fin))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body]in Finish.
assert(On:eval mid finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite On in Finish;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Finish;cbn iota in Finish;rewrite choose_child_shape in Finish.
destruct(seq_done _ _ _ _ Finish)as(z & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Rest)as(ep & Epi & Branch).
pose proof(Preserve ep Epi)as Same.
assert(Ke:eval ep kind_test=Some(ValWord(n2w 1)))by(change(eval(state_frame ep)kind_test=Some(ValWord(n2w 1)));rewrite Same;exact Kind).
unfold choose_child in Branch;rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite Ke in Branch.
split;[|exact(root_finish_clears_go ep fin Branch)].
apply(root_finish_indexed ep fin bs pl rows n bo arr tx log builder msg fence first);[change(mapped(state_frame ep));rewrite Same;exact M| |exact Branch].
apply(lookup_handles_data mid ep bs pl rows n bo arr tx log builder msg fence first G);[change(memory_globals(state_frame ep)=memory_globals(state_frame mid));now rewrite Same|exact(f_equal (@memaddrs _ _)Same)|exact(f_equal (@be _ _)Same)].
Qed.
End Qz1206.

Module Qz1207.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qz46 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz1c5 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qz1205 Qz11f8 Qz1206 Qz11da Qz11d3 Qzf42.
Definition indexed_driver_live {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
lookup_handles s bs pl rows n bo arr tx log builder msg fence first /\exists ev rec,frame_record ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\startup_stack s ev rec.
Lemma indexed_handles_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
state_frame t=state_frame s ->lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof. intros E I;exact(lookup_handles_data s t bs pl rows n bo arr tx log builder msg fence first I (f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E)). Qed.
Theorem indexed_iteration_at {F} root(s:state 64 F) lower bs pl rows n bo arr tx log builder msg fence first:
let L:=fun u=>indexed_driver_live u bs pl rows n bo arr tx log builder msg fence first in
let G:=fun u=>lookup_handles u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->
(forall a b,reached root s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->~unmodified_root a ->L a ->G b /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached root s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(~indexed_opcode_case a op) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
forall x y j,reached root s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->L x -> G y /\(enters_loop frame_guard y=true ->L y).
Proof.
intros L G M Finish Other.
assert(Gf:forall x y:state 64 F,state_frame y=state_frame x ->G x ->G y)by(exact(fun x y=>indexed_handles_frame x y _ _ _ _ _ _ _ _ _ _ _ _)).
assert(Lf:forall x y:state 64 F,state_frame y=state_frame x ->L x ->L y).
{ intros x y E (R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(startup_stack(state_frame y)ev rec);now rewrite E]]]]. }
intros x y j At Iter Work Time Before.
destruct(iteration_launch_results root s x y (path_code _ _ (proj1 M) _ _ At) At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- pose proof(Lf _ _ Frame Before)as Lm.
assert(Branch:G fin /\(has_word fin(strlit "go")(n2w 0) \/L fin)).
{ destruct(classic(unmodified_root mid))as[(Kind & Clean)|Rest];[|exact(Finish _ _ Site Done End Time Rest Lm)].
pose proof(path_mapped _ _ _ _ M Site)as Mm.
assert(Epi:forall ep,evaluate(Qz455.epilogue_call,mid)=(None,ep) ->state_frame ep=state_frame mid).
{ destruct Clean as[Ok|(w & Snap & Count)];intro ep;[exact(clean_epilogue_state mid ep (proj1 Mm) Ok)|exact(matched_epilogue_state mid ep w (proj1 Mm) Snap Count)]. }
destruct(framed_root_indexed_stops mid fin bs pl rows n bo arr tx log builder msg fence first Mm (proj1 Lm) Done Epi Kind End)as(Gend & Stop);split;[exact Gend|now left]. }
destruct Branch as(R & [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact R]].
+ intro On;destruct(frame_loop_enter _ On)as(w & Guard & Pos & _).
pose proof(leave_word x fin (strlit "done")(strlit "go")(n2w 0) ltac:(discriminate) Stop)as Go.
cbn[frame_guard eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=frame_call_state(before_selection x)pc)in *.
pose proof(Lf x a eq_refl Before)as La;destruct(frame_fetch_byte a out Body)as(op & Fetch).
assert(Next:L out).
{ destruct(classic(indexed_opcode_case a op))as[Test|Test];[|exact(Other a out op Site Fetch Test Body Time La)].
destruct La as(Ix & ev & rec & Fr & Low & Gap & Stack).
destruct(indexed_case_frame a out ev rec op bs pl rows n bo arr tx log builder msg fence first Test Fetch (path_mapped _ _ _ _ M Site) Fr Low Gap (conj Stack Ix) Body)as(S & Io).
split;[exact Io|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.

Theorem indexed_driver_iteration {F}(s:state 64 F) lower bs pl rows n bo arr tx log builder msg fence first:
let L:=fun u=>indexed_driver_live u bs pl rows n bo arr tx log builder msg fence first in
let G:=fun u=>lookup_handles u bs pl rows n bo arr tx log builder msg fence first in
mapped s ->
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->evaluate(frame_finish_select,a)=(None,b) ->
lower<=clock b ->~unmodified_root a ->L a ->G b /\(has_word b(strlit "go")(n2w 0) \/L b)) ->
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(~indexed_opcode_case a op) ->evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
forall x y j,reached driver s frame_iteration x ->evaluate(frame_iteration,x)=(None,y) ->source_work statement_steps frame_iteration x=Some j ->lower<=clock y ->L x -> G y /\(enters_loop frame_guard y=true ->L y).
Proof. exact(indexed_iteration_at driver s lower bs pl rows n bo arr tx log builder msg fence first). Qed.
End Qz1207.

Module Qz1208.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz324 Qz323 Qz2b8 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d Qz2bc.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Definition suspended_operand_stack {F}(s:state 64 F) parent:=exists base sp cap,
gas_cell s parent 8=Word base /\ gas_cell s parent 16=Word sp /\ gas_cell s parent 232=Word cap /\
w2n sp<=w2n cap /\ 0<w2n cap<=1024 /\ scratchStart<=w2n base /\ w2n base+32*w2n cap<=w2n parent.
Lemma suspend_placed_stack {F}(s:state 64 F) parent:
placed_stack s parent ->suspended_operand_stack s parent.
Proof. intros(base & sp & cap & fp & top & A & B & C & D & E & H & J & _);exists base,sp,cap;tauto. Qed.
Lemma suspended_stack_frame {F}(s t:state 64 F) parent:
(forall i,List.In i [8;16;232] ->gas_cell t parent i=gas_cell s parent i) ->
suspended_operand_stack s parent ->suspended_operand_stack t parent.
Proof.
intros Keep (base & sp & cap & A & B & C & Rest);exists base,sp,cap;
rewrite !Keep by(cbn;auto);auto.
Qed.
Lemma parent_switch_index {F}(s:state 64 F) child rec parent previous bs pl rows n bo arr tx log builder msg fence first:
startup_stack s child rec ->w2n child<=w2n parent ->suspended_operand_stack s parent ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
let u:=switch_parent s parent previous in
startup_stack u parent previous /\lookup_handles u bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(_ & _ & Empty & base0 & sp0 & cap0 & fp & top & _ & _ & _ & _ & _ & _ & _ & T & P & Low & Ord & High) Above
(base & sp & cap & A & B & C & Bounds & Cap & Floor & Roof) Ix u.
assert(Keys:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros key Ev Cur;unfold u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- split;[unfold active_child,u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold u,switch_parent;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold empty_word in *;rewrite Keys by discriminate;exact Empty|].
exists base,sp,cap,fp,top;rewrite !Keys by discriminate;repeat split;try assumption;try lia.
- apply(lookup_handles_heap_words s u _ _ _ _ _ _ _ _ _ _ _ _ Ix);try reflexivity.
intros key [<-|[<-|[<-|[]]]];apply Keys;discriminate.
Qed.



Import Qzf3a Qzf3f Qz1c5 Qz2c4 Qz1c6 Qz2a3 Qz455 Qz250 Qz2c1 Qz1a3.
End Qz1208.

Module Qz1209.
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
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.

Import Qz151 Qz150 Qz2b8 Qz2b7 Qz19e.
Import Qz44b.
Import Qz44e Qz450 Qz44f Qz44a.
Import Qzf39 Qz45b Qz44d Qz2f0.
Import Qz1c5 Qz1c6 Qz8c Qzdb Qz50 Qz7f Qz34d Qz3c Qz60 Qz455 Qz459 Qz456 Qz451 Qz457 Qz25f Qz250 Qz251 Qz454 Qz7e Qz5 Qz1d Qz45a Qz47c Qz1c2 Qzc Qz10 Qz3 Qz19d.
Import Qz2df Qz2e5 Qz2f1 Qz2e4 Qz2e3 Qz2c1 Qz2cd Qz1c1.
Lemma finish_catch_body {F}(s t:state 64 F) exn:
code s=guest_table ->FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(child_catch,s)=(None,t) ->
exists err ls u rv,exn=ValWord err /\FLOOKUP ls(strlit "err")=Some(ValWord err) /\
evaluate(function_body guestFn_frame_exception,set_locals ls(dec_clock s))=(Some(panSem.Return rv),u) /\state_frame t=state_frame u.
Proof.
intros C Err Call;destruct(ordinary_call_exit _ _ _ _ _ Call Logic.I) as(vs & b & ls & sh & rv & z & Args & L & Body & _ & ->).
cbn [child_catch extra.OPT_MMAP eval] in Args;rewrite Err in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "frame_exception")=Some([(strlit "err",One)],(function_body guestFn_frame_exception,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool eqn:A;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in A as [_ Shape];apply bool_decide_spec in Shape.
destruct(single_arg_word _ _ Shape) as [err ->].
lazymatch type of Body with evaluate(_,set_locals ?ls _) =_=>exists err,ls,z,rv end;repeat split;exact Body || reflexivity.
Qed.
End Qz1209.

Module Qz120a.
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
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150.
Import Qz44b Qz44d.
Import Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz51 Qz50 Qz3c.

Import Qz45b.
Import Qz352 Qz2f5 Qz2b8 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.
Import Qz45d Qz45e.

Import Qz45f.
Import Qz460.
Import Qz46f.
Import Qz470.
Import Qz471 Qz472.
Import Qz473 Qz475.
Import Qz2cd Qz2c1.
Import Qz2d4 Qz2bf Qzd9 Qz152 Qz2ce Qz2cb Qz2e4 Qze5 Qz4c Qz7f Qz2e3.
Import lemmas.
Import Qz14f Qz3fa Qza4.
Import Qz11f0 Qz192 Qz29f Qzd8 Qz2be Qz7 Qz3c.
Import Qz11f1.
Definition output_window {F}(s:state 64 F)(rec:word 64):=exists size,
has_word s(strlit "out_size")size /\ forall len,eval s(child_gas_load 128)=Some(ValWord len) ->
let copied:=N.min(w2n size)(w2n len) in copied=0 \/exists base off,
eval s(gas_load(strlit "ev")24)=Some(ValWord base) /\has_word s(strlit "out_start")off /\
w2n(base+off)%w+copied<=w2n rec.




Lemma copied_message_output {F}(s t:state 64 F) ev rec tail:
code s=guest_table ->separated_records ev rec tail ->output_window s rec ->
evaluate(cleanup_copy,s)=(None,t) ->
forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo (size & Size & Window) Run a High.
assert(Range:selected_output_range s 0 (w2n rec)).
{ exists size;split;[exact Size|intros len Read;destruct(Window len Read)as[Z|(base & off & Base & Off & W)]];
[now left|right;exists base,off;auto 7 using N.le_0_l]. }
pose proof(proj1(placed_basic _ _ _ Geo))as Room;pose proof(proj1(proj2 Geo))as Gap.
exact(selected_copy_frame s t 0 (w2n rec) C ltac:(lia) Range Run a (or_intror High)).
Qed.
End Qz120a.

Module Qz120b.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz324 Qz323 Qz2b8 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d Qz2bc.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qzf3a Qz454 Qz2c1 Qz1c5 Qz250 Qz1a3 Qz19d Qz2ff.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1 Qz2f5 Qz46.





Import Qz113c Qz843 Qz120a.


Lemma empty_copy_range {F}(s:state 64 F) size (ev:word 64):
has_word s(strlit "out_size")size -> (size=n2w 0 \/eval s(child_gas_load 128)=Some(ValWord(n2w 0))) ->
selected_output_range s scratchStart(w2n ev).
Proof.
intros Size Empty;exists size;split;[exact Size|intros len Read;left].
destruct Empty as[->|E];[change(N.min 0 (w2n len)=0);apply N.min_0_l|rewrite E in Read;injection Read as <-;apply N.min_0_r].
Qed.

Import Qz47d Qz95f Qz47c Qz47f Qz487 Qz2bc Qz485 Qz481 Qz324.



Import Qz60f.
End Qz120b.

Module Qz120c.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b8 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d Qz2bc.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qzf3a Qz454 Qz2c1 Qz1c5 Qz250 Qz1a3 Qz19d.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1 Qz2f5 Qz46.
Import Qz95e Qz485 Qz487 Qz47f Qz2ff Qz120b Qz324.
Lemma zero_retdata_index {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
eval s(child_gas_load 128)=Some(ValWord(n2w 0)) ->evaluate(message_set_retdata,s)=(None,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr ((Ev & Cur & (empty & Empty) & base & sp & cap & fp & top & A & B & C & Height & Cap & Floor & Roof & Top & Fp & Low & Ord & High) & Ix) Len Run.
destruct(zero_message_set_retdata s t ev empty (proj1 M) Len Ev Empty Run)as(G & Keep).
destruct Fr as(FloorEv & Limit & _);change(w2n ev+280<=2965299200)in Limit.
assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Cells:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
split.
- split;[unfold active_child;rewrite G;exact Ev|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite G;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+ intros;now rewrite G.
+ intros addr Lo;apply Keep;intros i I Eq;subst addr;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Lo by lia;lia.
Qed.
Lemma message_result_push_check p:p=failed_message_result \/p=cleanup_result ->
checked_effects(effect_function stack_effect 1)(message_result_push p)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
End Qz120c.

Module Qz120d.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qzf3a Qz454 Qz2c1 Qz1c5 Qz250 Qz1a3 Qz19d.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1 Qz46.
Import Qz95e Qz485 Qz487 Qz47f Qz2ff Qz120b Qz324.
Import Qz2bf Qz489 Qz2a5 Qz2b8 Qz2f5 Qz2bc Qzdb Qz120c.
Definition failed_accounting:prog 64:=Seq child_merge_call refund_if_charged.
Definition accounting_helpers:=List.map strlit ["incorporate_child_on_error";"credit_state_gas_refund";"min"].
Definition accounting_slots:list N:=[64;72;184;192].
Example accounting_footprint_check:
forallb(bound_slot_routine(member_name accounting_helpers)accounting_slots)accounting_helpers=true /\
forallb(preserves_key(strlit "ev")4)accounting_helpers=true /\
bound_frame_writes(member_name accounting_helpers)accounting_slots failed_accounting=true /\checked_writes failed_accounting=true.
Proof. vm_compute;auto. Qed.
Lemma failed_accounting_key {F}(s t:state 64 F) r key:
code s=guest_table ->evaluate(failed_accounting,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run;refine(run_keeps_key key (member_name accounting_helpers) _ (failed_accounting,s) C _ r t Run);vm_compute;reflexivity.
Qed.
Lemma failed_accounting_frame {F}(s t:state 64 F) ev r:
code s=guest_table ->active_child s ev ->evaluate(failed_accounting,s)=(r,t) ->
forall a,(forall i,List.In i accounting_slots ->a<>(ev+n2w i)%w) ->memory t a=memory s a.
Proof.
intros C E Run a Apart;destruct accounting_footprint_check as(Calls & Keys & Writes & Check).
assert(Sep:table_writes_separate failed_accounting s a)by(exact(bound_slots_separate _ _ _ _ _ _ C E (slot_globals_checked _ _ Keys)(bound_slot_calls_checked _ _ Calls) Writes Apart)).
exact(run_memory_cell failed_accounting s a C Sep (failed_accounting,s)(reached_root _ _) Check r t Run).
Qed.
Theorem failed_accounting_index {F}(s t:state 64 F) ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(failed_accounting,s)=(r,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (FloorEv & Limit & _) ((Ev & Cur & (empty & Empty) & base & sp & cap & fp & top & A & B & C & Height & Cap & Floor & Roof & Top & Fp & Low & Ord & High) & Ix) Run.
change(w2n ev+280<=2965299200)in Limit;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
pose proof(failed_accounting_frame s t ev r(proj1 M)Ev Run)as Keep.
pose proof(failed_accounting_key s t r)as All;assert(Keys:forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intro k;exact(All k(proj1 M)Run)).
assert(Cells:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply Keep;intros j J Eq;apply(f_equal w2n)in Eq.
destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
split.
- split;[unfold active_child;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,cap,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys;tauto.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(lookup_handles_heap_words s t _ _ _ _ _ _ _ _ _ _ _ _ Ix);try assumption.
+ intros;apply Keys.
+ intros addr Lo;apply Keep;intros i I Eq;subst addr;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in Lo by lia;lia.
Qed.

Import Qz47c Qz481.
Lemma cleanup_step_then {F} p q(s t:state 64 F) r:
@avoids_evm_error F p ->code s=guest_table ->evaluate(Seq p q,s)=(r,t) ->
(r=None \/exists x,r=Some(Exception(strlit "EvmErr")x)) ->
exists u,evaluate(p,s)=(None,u) /\evaluate(q,u)=(r,t).
Proof.
intros Safe C Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s))as[[o|]u]eqn:P;[|eauto].
injection Run as <- <-;destruct Flow as[Bad|(exn & [= ->])];[discriminate|exfalso;exact(Safe s u exn C P)].
Qed.



Import Qz60f Qz120b Qz11f1 Qz250 Qz2c1 Qz2ff.
End Qz120d.

Module Qz120e.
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
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e Qz3c Qzdb.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51 Qz2f0.
Import list.
Import Qz17 Qz355 Qz449 Qz2b2.
Import Qz34d.
Import Qz151 Qz150.
Import Qz44b Qz44d.
Import Qz450 Qz44f Qz44a.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz51 Qz50 Qz3c.

Import Qz45b.
Import Qz352 Qz2f5 Qz2b8 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.
Import Qz45d Qz45e.

Import Qz45f.
Import Qz460.
Import Qz46f.
Import Qz470.
Import Qz471 Qz472.
Import Qz473 Qz475.
Import Qz2cd Qz2c1.
Import Qz2d4 Qz2bf Qzd9 Qz152 Qz2ce Qz2cb Qz2e4 Qze5 Qz4c Qz7f Qz2e3.
Import lemmas.
Import Qz14f Qz3fa Qza4.
Import Qz11f0 Qz192 Qz29f Qzd8 Qz2be Qz7 Qz3c.
Import Qzc Qz10 Qz11 Qz8f Qzd2 Qz15f Qz91.






Import Qz25f.







Import Qz11f1.



Import Qz47d Qz47c Qz2bc Qz47f Qz487 Qz250 Qz170 Qz1a7.
Lemma copy_false_grade {F} g p q (s:state 64 F) k m:
eval s g=Some(ValWord(n2w 0)) ->source_work statement_steps(If g p q)s=Some k ->
source_work statement_steps q s=Some m ->k=1+operand_steps g+m.
Proof.
intros G W M;rewrite source_work_unfold in W;cbn[work_layer]in W;rewrite G in W.
change(prefix_grade (statement_steps(If g p q))(work_layer statement_steps (source_work statement_steps) q s)=Some k)in W.
rewrite source_work_unfold in M;rewrite M in W;now injection W.
Qed.
End Qz120e.

Module Qz120f.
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
Import Qz3 Qz5 Qz1 Qza Qz19 Qz17 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30 Qz72.

Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Local Opaque evaluate.
Import Qzd9.


Import Qzda.

Import Qzdb Qz46 Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.
Import alignment.
Local Opaque guest_table.

Import Qze5.

Import Qz150.
Import Qz151 Qz352.
Import Qz44a Qz44f Qz323 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d.
Import Qz50.
Import Qz47a Qz1207 Qzef9 Qzedb Qz11f6 Qz11d3 Qzd8a Qz2b2 Qze5f.
Import Qz1208 Qz1203 Qzef8 Qz1202 Qz1209 Qzf3a Qz454 Qz2c1 Qz250 Qz1a3 Qz19d.
Import Qz2be Qz455 Qzed6 Qz131 Qzdff Qzed7 Qz45f Qz3c Qz159 Qz11f8 Qz460.
Import Qz11f1 Qz46.
Import Qz95e Qz485 Qz487 Qz47f Qz2ff Qz120b Qz324.
Import Qz2bf Qz489 Qz2a5 Qz2b8 Qz2f5 Qz2bc Qzdb Qz120c.
Import Qz120d Qz8f Qzc Qz10 Qz11 Qz1c5 Qz120e Qz3fb Qz95d Qz25f Qz18a.




Definition length_guard:=Cmp Equal (Var Local(strlit "n"))(panLang.Const(n2w 0)):exp 64.
End Qz120f.

Module Qz1210.
Import alist.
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
Import Qz3 Qz5 Qz1 Qz7f Qzd9 Qzdb Qz4c Qz8c Qze5 Qzd8a Qz1a2 Qz1b Qz17 Qzc Qz10 Qz3fa Qza4 Qz15f Qz172 Qz2f5 Qz2a5 Qz170 Qz8f Qz3e Qz7 Qz4d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz49 Qz11ef Qz95d Qz15e Qz7f Qz8f Qz63 Qz152 Qz16f.
Import Qz11f2 Qz324 Qz170 Qz1a7 Qz120f Qz47c Qz485 Qz18a.
Import Qz613 Qz131 Qz29f.
Lemma returned_retdata_copy_length {F}(s t:state 64 F) len:mapped s ->has_word s(strlit "n")len ->
evaluate(retdata_copy,s)=(None,t) ->w2n len<=heapEnd+31.
Proof.
intros M N E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Call & _ & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "n"))=Some(ValWord len))in N;rewrite N in Args.
destruct(eval s(Var Local(strlit "dst")))as[av|]in Args;try discriminate Args;destruct(eval s(Var Local(strlit "p")))as[src|]in Args;try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of av=One)by(inversion Shape;subst;cbn in *;auto).
destruct av as[[dst]| |];try discriminate Sh.
lazymatch type of Call with evaluate(_,?en)=_=>apply(memcpy_unsigned_limit en z dst len rv M);[| |exact Call]end;
unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];try rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma returned_retdata_body_length {F}(s t:state 64 F) len rv:mapped s ->has_word s(strlit "n")len ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->w2n len<=heapEnd+31.
Proof.
intros M N E;destruct(decide(len=n2w 0))as[->|NZ];[change(0<=heapEnd+31);lia|].
assert(Z:eval s retdata_zero_test=Some(ValWord(n2w 0)))by(cbn[retdata_zero_test eval];rewrite N;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity).
change(evaluate(Seq(If retdata_zero_test clear_return_data panLang.Skip)retdata_nonzero,s)=(Some(panSem.Return rv),t))in E.
apply(skipped_guard _ _ _ _ _ _ Z)in E;rewrite retdata_tail_site in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(c & a & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(d & b & _ & Body & ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(seq_return_after retdata_capacity_test retdata_tail entry b rv (fun a b v Run=>falls_through_sound retdata_capacity_test eq_refl a b _ Run) Body)as(u & Grow & Tail).
destruct(seq_return_after retdata_copy retdata_publish u b rv (frame_statement_exit retdata_copy eq_refl) Tail)as(v & Copy & _).
apply(returned_retdata_copy_length u v len (mapped_preserved _ _ _ _ Grow M));[|exact Copy].
unfold has_word;rewrite(frame_slot_sound(strlit "n")retdata_capacity_test eq_refl entry u None Grow Logic.I);unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N.
Qed.
Theorem returned_message_retdata_length {F}(s t:state 64 F):mapped s ->evaluate(message_set_retdata,s)=(None,t) ->
exists len,eval s(child_gas_load 128)=Some(ValWord len) /\ w2n len<=heapEnd+31.
Proof.
intros M E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & _).
change(extra.OPT_MMAP(eval s)[child_gas_load 120;child_gas_load 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(child_gas_load 120))as[v|]in Args;try discriminate Args.
destruct(eval s(child_gas_load 128))as[x|]eqn:N;try discriminate Args.
destruct(scalar_load_word _ _ _ N)as(len & ->);injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
exists len;split;[reflexivity|lazymatch type of Run with evaluate(_,?en)=_=>exact(returned_retdata_body_length en z len rv M eq_refl Run)end].
Qed.
End Qz1210.

Module Qz1211.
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
Import Qz3 Qz5 Qz1 Qz7f Qzd9 Qzdb Qz4c Qz8c Qze5 Qzd8a Qz1a2 Qz1b Qz17 Qzc Qz10 Qz3fa Qza4 Qz15f Qz172 Qz2f5 Qz2a5 Qz170 Qz8f Qz3e Qz7 Qz4d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz49 Qz11ef Qz95d Qz15e Qz7f Qz8f Qz63 Qz152 Qz16f.
Import Qz46 Qz11f2 Qzca Qz4b Qz162.
Import Qz131 Qz11f3 Qz485 Qz18a Qzde9.
Import alignment.
Import Qz11f4 Qz11f9 Qz11f8 Qz11d3 Qz1192 Qzd6c Qzedb Qz11f6 Qzef9 Qz2e4.
Import Qz11fc Qz11fa Qz3fa Qz39b Qz9fd.
Definition owned_return_buffer {F}(s:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first:=
exists hp old fresh warm dst cap,indexed_lookup_layout s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
gas_cell s ev 144=Word dst /\gas_cell s ev 216=Word cap /\ w2n dst+w2n cap<=w2n hp /\
disjoint_cells (lookup_layout_cell bs tx msg ((old++fresh)++warm)) (overlaps_bytes(w2n dst)(w2n cap)).
Theorem allocated_owned_return_buffer {F}(s t:state 64 F) ev len cap bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->active_child s ev ->
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->
eval s(child_gas_load 128)=Some(ValWord len) ->eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->
w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(message_set_retdata,s)=(None,t) ->
owned_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (Floor & Roof & _) Ev Ix Len Cap Grow Fit Run.
destruct(lookup_layout_exists s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & Layout).
pose proof(proj1 Layout)as(H & Ah & Lim & _).
change(w2n heap_limit<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(fresh_message_retdata s t ev hp len cap (proj1 M) Ev H Lim Floor ltac:(lia) Len Cap Grow Fit Run)
as(Keys & Bounds & Ptr & Count & Alloc & Words).
set(stop:=grown_retdata_heap hp len)in *.
pose proof(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm (proj1 Layout))as Below.
exists stop,old,fresh,warm,hp,len;split.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(indexed_lookup_layout_frame s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Layout);try assumption.
+ unfold heap_ptr_at;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
+ unfold stop,grown_retdata_heap,heap_next;apply aligned_align.
+ lia.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ intros a Live;specialize(Below a Live);apply Words;[auto|intros i I Eq;subst a;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Below by lia;lia].
- split;[exact Ptr|split;[exact Alloc|split;[lia|intros a Live [_ Hit];specialize(Below a Live);lia]]].
Qed.
Lemma retdata_parent_read {F}(s:state 64 F) ev i w:
mapped s ->frame_record ev ->active_child s ev ->List.In i [144;216] ->gas_cell s ev i=Word w ->
eval s(gas_load(strlit "ev")i)=Some(ValWord w).
Proof. intros M Fr Ev I Mem;apply(frame_slot_read s ev i w Ev);[apply(scalar_frame_access s ev i M Fr);destruct I as[<-|[<-|[]]];reflexivity || lia|exact Mem]. Qed.
Theorem reused_owned_return_buffer {F}(s t:state 64 F) ev rec len cap bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->startup_stack s ev rec ->
owned_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
eval s(child_gas_load 128)=Some(ValWord len) ->gas_cell s ev 216=Word cap ->
len<>n2w 0 ->w2n len<=w2n cap ->w2n len+32<dimword 64 ->evaluate(message_set_retdata,s)=(None,t) ->
startup_stack t ev rec /\ owned_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr (Ev & Cur & (empty & Empty) & base & sp & capacity & fp & top & A & B & C & Height & Cap & BaseFloor & End & Top & Fp & Low & Ord & High)
(hp & old & fresh & warm & dst & saved & Layout & Dst & Size & Room & Disj) Len SC NZ Reuse Fit Run.
rewrite SC in Size;injection Size as <-.
pose proof(proj1 Layout)as(H & Al & Lim & _);pose proof Fr as(Floor & Roof & _).
change(w2n heap_limit<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(source_work_total statement_steps message_set_retdata s)as(k & W).
destruct(reused_message_retdata s t ev dst cap len k (proj1 M) Ev Len
(retdata_parent_read s ev 216 cap M Fr Ev ltac:(cbn;auto) SC)
(retdata_parent_read s ev 144 dst M Fr Ev ltac:(cbn;auto) Dst) NZ Reuse Fit ltac:(lia) Run W)as(_ & Keys & Count & Words).
assert(Cells:forall i,List.In i [8;16;232;144;216] ->gas_cell t ev i=gas_cell s ev i).
{ intros i I;apply Words;[right|intro Eq;apply(f_equal w2n)in Eq];destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite ?frame_slot_offset in * by lia;lia. }
split.
- split;[unfold active_child;now rewrite Keys|split;[now rewrite Keys|split;[exists empty;now rewrite Keys|]]].
exists base,sp,capacity,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys;tauto.
- exists hp,old,fresh,warm,dst,cap;split;[|rewrite (Cells 144 ltac:(cbn;tauto)),(Cells 216 ltac:(cbn;tauto));tauto].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(indexed_lookup_layout_frame s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout);try assumption;try apply Keys.
+ unfold heap_ptr_at;rewrite Keys;exact H.
+ lia.
+ intros a Live;apply Words.
* specialize(Disj a Live);unfold overlaps_bytes in Disj;lia.
* intro Eq;subst a;pose proof(lookup_layout_below s _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm (proj1 Layout) _ Live)as Below.
rewrite frame_slot_offset in Below by lia;lia.
Qed.
End Qz1211.

Module Qz1212.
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
Import Qz3 Qz5 Qz1 Qz7f Qzd9 Qzdb Qz4c Qz8c Qze5 Qzd8a Qz1a2 Qz1b Qz17 Qzc Qz10 Qz3fa Qza4 Qz15f Qz172 Qz2f5 Qz2a5 Qz170 Qz8f Qz3e Qz7 Qz4d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz49 Qz11ef Qz95d Qz15e Qz7f Qz8f Qz63 Qz152 Qz16f.
Import Qz46 Qz11f2 Qzca Qz4b Qz162.
Import Qz131 Qz11f3 Qz485 Qz18a Qzde9.
Import alignment.
Import Qz11f4 Qz11f9 Qz11f8 Qz11d3 Qz1192 Qzd6c Qzedb Qz11f6 Qzef9 Qz2e4.
Theorem fresh_retdata_index {F}(s t:state 64 F) ev rec len cap bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
eval s(child_gas_load 128)=Some(ValWord len) ->eval s(gas_load(strlit "ev")216)=Some(ValWord cap) ->
w2n cap<w2n len ->w2n len+32<dimword 64 ->evaluate(message_set_retdata,s)=(None,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M (Floor & Roof & Al) ((Ev & Cur & (empty & Empty) & base & sp & capacity & fp & top & A & B & C & Height & Cap & BaseFloor & End & Top & Fp & Low & Ord & High) & Ix) Len Size Grow Fit Run.
pose proof Ix as (((hp & old & fresh & warm & H & AH & Lim & _) & _) & _).
change(w2n heap_limit<=w2n ev)in Floor;change(w2n ev+280<=2965299200)in Roof;assert(Small:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct(fresh_message_retdata s t ev hp len cap (proj1 M) Ev H Lim Floor ltac:(lia) Len Size Grow Fit Run)
as(Keys & Bounds & Ptr & Count & Alloc & Words).
set(stop:=grown_retdata_heap hp len)in *.
assert(Cells:forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i).
{ intros i In;apply Words;[right;destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by lia;lia|].
intros j J Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in Eq by lia;lia. }
split.
- split;[unfold active_child;now rewrite Keys,FLOOKUP_UPDATE|split;[now rewrite Keys,FLOOKUP_UPDATE|split;[exists empty;now rewrite Keys,FLOOKUP_UPDATE|]]].
exists base,sp,capacity,fp,top;rewrite !Cells by(cbn;auto);rewrite !Keys,!FLOOKUP_UPDATE;tauto.
- apply(growing_lookup_handles s t _ _ _ _ _ _ _ _ _ _ _ _ hp stop Ix).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
constructor;try assumption.
+ unfold heap_ptr_at;rewrite Keys,FLOOKUP_UPDATE;reflexivity.
+ unfold stop,grown_retdata_heap,heap_next;apply aligned_align.
+ lia.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ now rewrite Keys,FLOOKUP_UPDATE.
+ intros a Below;apply Words;[auto|intros i I Eq;subst a;destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset in Below by lia;lia].
Qed.
End Qz1212.

Module Qz1213.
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
Import Qz3 Qz5 Qz1 Qz7f Qzd9 Qzdb Qz4c Qz8c Qze5 Qzd8a Qz1a2 Qz1b Qz17 Qzc Qz10 Qz3fa Qza4 Qz15f Qz172 Qz2f5 Qz2a5 Qz170 Qz8f Qz3e Qz7 Qz4d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz49 Qz11ef Qz95d Qz15e Qz7f Qz8f Qz63 Qz152 Qz16f.
Import Qz46 Qz11f2 Qzca Qz4b Qz162.
Import Qz131 Qz11f3 Qz485 Qz18a Qzde9.
Import alignment.
Import Qz11f4 Qz11f9 Qz11f8 Qz11d3 Qz1192 Qzd6c Qzedb Qz11f6 Qzef9 Qz2e4.
Import Qz11fc Qz11fa Qz3fa Qz39b Qz9fd.
Import Qz1210 Qz1211 Qz1212 Qz120c Qz29f.
Definition ready_message_retdata {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=
forall len cap,eval s(child_gas_load 128)=Some(ValWord len) ->gas_cell s ev 216=Word cap ->len<>n2w 0 ->
w2n len<=w2n cap ->owned_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first.
Theorem returning_retdata_index {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
ready_message_retdata s ev bs pl rows n bo arr tx log builder msg fence first ->
evaluate(message_set_retdata,s)=(None,t) ->indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first /\
(eval s(child_gas_load 128)<>Some(ValWord(n2w 0)) ->owned_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first).
Proof.
intros M Fr I Ready Run;destruct(returned_message_retdata_length s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ];[split;[exact(zero_retdata_index s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I Len Run)|tauto]|].
destruct(gas_cell s ev 216)as[cap]eqn:Capacity.
pose proof(retdata_parent_read s ev 216 cap M Fr (proj1(proj1 I)) ltac:(cbn;auto) Capacity)as Cap.
pose proof(Ready _ _ Len Capacity NZ)as Reuse.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
- split;[exact(fresh_retdata_index s t ev rec len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr I Len Cap Grow Fit Run)|intro;exact(allocated_owned_return_buffer s t ev len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr (proj1(proj1 I)) (proj2 I) Len Cap Grow Fit Run)].
- specialize(Reuse Within).
destruct(reused_owned_return_buffer s t ev rec len cap _ _ _ _ _ _ _ _ _ _ _ _ M Fr (proj1 I) Reuse Len Capacity NZ Within Fit Run)as(Stack & Own).
split;[split;[exact Stack|destruct Own as(hp & old & fresh & warm & dst & cap' & Layout & _);exact(proj2 Layout)]|auto].
Qed.
End Qz1213.

Module Qz1214.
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
Import Qz3 Qz5 Qz1 Qz7f Qzd9 Qzdb Qz4c Qz8c Qze5 Qzd8a Qz1a2 Qz1b Qz17 Qzc Qz10 Qz3fa Qza4 Qz15f Qz172 Qz2f5 Qz2a5 Qz170 Qz8f Qz3e Qz7 Qz4d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz49 Qz11ef Qz95d Qz15e Qz7f Qz8f Qz63 Qz152 Qz16f.
Import Qz46 Qz11f2 Qzca Qz4b Qz162.
Import Qz131 Qz199 Qz1140 Qz113e Qz966.
Fixpoint returning_suffix (p:prog 64):prog 64:=match p with
| Seq a (panLang.Return _ as b)=>Seq a b
| Seq _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>returning_suffix q
| _=>p end.
Fixpoint returning_prefix (p:prog 64):bool:=match p with
| Seq _ (panLang.Return _)=>true
| Seq a q=>falls_through a && returning_prefix q
| Dec _ _ _ q|DecCall _ _ _ _ q=>returning_prefix q
| _=>true end.
End Qz1214.

Module Qz1215.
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
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz126 Qz131 Qzdb Qz90.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import alignment.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.
Import Qz2aa Qz29a.
Import Qz17.
Import Qz2b0 Qz2ea Qz2b2.
Import Qz2a6 Qz2b4 Qz2b3 Qz2a5.
Import Qz2eb Qz150.
Import Qz113f Qz113c Qz966 ProtectedGlobal Qz843 Qz5f.
Import Parameters.
Import Qz1214 Qz1213.


Import Qz11a9 Qzd8e Qzed0.


Lemma zero_capacity_ready {F}(s:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:
gas_cell s ev 216=Word(n2w 0) ->ready_message_retdata s ev bs pl rows n bo arr tx log builder msg fence first.
Proof. intros Zero len cap _ Cap NZ Le;rewrite Zero in Cap;injection Cap as <-;change(w2n len<=0)in Le;exfalso;apply NZ;rewrite <-(n2w_w2n len);f_equal;lia. Qed.
End Qz1215.

Module Qz1216.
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
Import Qz3 Qz5 Qz1 Qz7f Qzd9 Qzdb Qz4c Qz8c Qze5 Qzd8a Qz1a2 Qz1b Qz17 Qzc Qz10 Qz3fa Qza4 Qz15f Qz172 Qz2f5 Qz2a5 Qz170 Qz8f Qz3e Qz7 Qz4d.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import asm.
Import Qz11 Qz49 Qz11ef Qz95d Qz15e Qz7f Qz8f Qz63 Qz152 Qz16f.
Import Qz46 Qz11f2 Qzca Qz4b Qz162.
Import Qz131 Qz11f3 Qz485 Qz18a Qzde9.
Import alignment.
Import Qz11f4 Qz11f9 Qz11f8 Qz11d3 Qz1192 Qzd6c Qzedb Qz11f6 Qzef9 Qz2e4.
Import Qz11fc Qz11fa Qz3fa Qz39b Qz9fd.
Import Qz1210 Qz1211 Qz1212 Qz120c Qz29f.
Import Qz3fb Qz1213 Qz1214 Qz1215 Qz7e Qz3c Qza8 Qz95e.
Definition valid_return_buffer {F}(s:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first:=
gas_cell s ev 216=Word(n2w 0) \/owned_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first.
Lemma valid_ready {F}(s:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first:
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->
ready_message_retdata s ev bs pl rows n bo arr tx log builder msg fence first.
Proof. intros[Z|O];[now apply zero_capacity_ready|intros len cap N C NZ Fit;exact O]. Qed.
Lemma empty_retdata_capacity_body {F}(s t:state 64 F) ev rv:
active_child s ev ->has_word s(strlit "n")(n2w 0) ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return rv),t) ->gas_cell t ev 216=Word(n2w 0).
Proof.
intros Ev N E.
lazymatch type of E with evaluate(?p,s)=_=>let code:=eval cbn[function_body guestFn_set_retdata body]in p in change(evaluate(code,s)=(Some(panSem.Return rv),t))in E end.
destruct(guarded_returns s t _ clear_return_data _ rv eq_refl E)as(w & Test & Path);rewrite(zero_guard_local _ _ _ _ N Test)in Path.
change(evaluate(clear_return_data,s)=(Some(panSem.Return rv),t))in Path;rewrite clear_return_shape in Path.
destruct(return_after_store _ _ _ _ _ _ Path)as(u & U & R);destruct(return_after_store _ _ _ _ _ _ R)as(v & V & Last).
destruct(return_after_store _ _ _ _ _ _ Last)as(z & Z & End);apply return_zero_state in End;subst t.
destruct(store_keeps_bindings _ _ _ _ U)as(_ & Gu);destruct(store_keeps_bindings _ _ _ _ V)as(_ & Gv).
assert(Ev':active_child v ev)by(unfold active_child;rewrite Gv,Gu;exact Ev).
destruct(stored_word v z _ (panLang.Const(n2w 0)) _ (n2w 0)(gas_address_eval _ _ ev 216 Ev')eq_refl Z)as(_ & Cell & _);exact Cell.
Qed.
Lemma zero_result_capacity {F}(s t:state 64 F)ev:
code s=guest_table ->active_child s ev ->eval s(child_gas_load 128)=Some(ValWord(n2w 0)) ->
evaluate(message_set_retdata,s)=(None,t) ->gas_cell t ev 216=Word(n2w 0).
Proof.
intros C Ev N E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[child_gas_load 120;child_gas_load 128]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite N in Args;destruct(eval s(child_gas_load 120))as[v|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>exact(empty_retdata_capacity_body en z ev rv Ev eq_refl Run)end.
Qed.
Theorem returning_valid_buffer {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->indexed_stack_state s ev rec bs pl rows n bo arr tx log builder msg fence first ->
valid_return_buffer s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(message_set_retdata,s)=(None,t) ->
indexed_stack_state t ev rec bs pl rows n bo arr tx log builder msg fence first /\valid_return_buffer t ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Ix V E;destruct(returning_retdata_index s t ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix (valid_ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ V) E)as(It & Own).
split;[exact It|destruct(classic(eval s(child_gas_load 128)=Some(ValWord(n2w 0))))as[Zero|NZ];[left;exact(zero_result_capacity _ _ ev(proj1 M)(proj1(proj1 Ix))Zero E)|right;exact(Own NZ)]].
Qed.
End Qz1216.

Module Qz1217.
Import Base Classical.
Import words.
Import panSem.
Import Qz39b Qz843.
Open Scope N_scope.
Definition suspended_output_cells(parent rec:word 64):footprint:=fun a=>
(exists i,List.In i [32;216] /\a=(parent+n2w i)%w) \/ (exists i,List.In i [48;72;80] /\a=(rec+n2w i)%w).
Definition suspended_output(parent rec:word 64):heap_assertion.
Proof.
refine {|cells:=suspended_output_cells parent rec;
holds:=fun m=>m(parent+n2w 216)%w=Word(n2w 0) /\w2n(load_table m rec 48)<=w2n parent /\
(load_table m rec 80=n2w 0 \/w2n(load_table m rec 72)+w2n(load_table m rec 80)<=w2n(load_table m parent 32))|}.
intros m n Same H.
assert(P:forall i,List.In i [32;216] ->n(parent+n2w i)%w=m(parent+n2w i)%w)by(intros i I;apply Same;left;exists i;auto).
assert(R:forall i,List.In i [48;72;80] ->n(rec+n2w i)%w=m(rec+n2w i)%w)by(intros i I;apply Same;right;exists i;auto).
unfold load_table in *;rewrite !P,!R by(cbn;auto);exact H.
Defined.
End Qz1217.

Module Qz1218.
Import Base Classical.
Import words.
Import panSem.
Import Qz39b Qz950 Qzf61 Qz2da Qz46 Qze5 Qz1216.
Open Scope N_scope.
Import Qz1217.
Definition suspended_output_cells:=Qz1217.suspended_output_cells.
Definition suspended_output:=Qz1217.suspended_output.
Lemma suspended_output_valid {F}(s:state 64 F)parent rec bs pl rows n bo arr tx log builder msg fence first:
holds(suspended_output parent rec)(memory s) ->valid_return_buffer s parent bs pl rows n bo arr tx log builder msg fence first.
Proof. intros[Zero _];left;exact Zero. Qed.
Lemma suspended_cells_outside child parent rec:
frame_record parent ->frame_record child ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
forall addr,cells(suspended_output parent rec)addr ->handler_outside child rec addr.
Proof.
intros (_ & End & _) (_ & Endc & _) Gap Above addr [(i & In & ->)|(i & In & ->)].
- change(w2n parent+280<=2965299200)in End;assert(Small:i<280)by(destruct In as[<-|[<-|[]]];lia).
assert(High:w2n child+280<=w2n(parent+n2w i)%w)by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[intros j J;apply above_field_disjoint;[exact High|repeat destruct J as[<-|J];try contradiction;lia]|].
intro Eq;apply(f_equal w2n)in Eq;rewrite (frame_slot_offset rec 32)in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply(band_slot_outside child rec rec i Gap).
+ change(w2n child+280<=2965299200)in Endc;change(dimword 64)with 18446744073709551616;lia.
+ now left.
+ destruct In as[<-|[<-|[<-|[]]]];lia.
+ destruct In as[<-|[<-|[<-|[]]]];lia.
Qed.
Theorem suspended_output_frame {F}(s t:state 64 F) child parent rec:
frame_record parent ->frame_record child ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
(forall addr,handler_outside child rec addr ->memory t addr=memory s addr) ->
holds(suspended_output parent rec)(memory s) ->holds(suspended_output parent rec)(memory t).
Proof.
intros P C Gap Above Keep;apply holds_local;intros a Own;apply Keep;exact(suspended_cells_outside child parent rec P C Gap Above a Own).
Qed.
End Qz1218.

Module Qz1219.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzdef Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qzed2 Qz2df Qz2b2 Qz2d9 Qzc Qz10.
Import Qz7f Qz1a8 Qz4fa Qzed3 Qz4f4 Qzdb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz504 Qz502 Qz150 Qz4eb Qz5f Qz2b0 Qz46.
Import Qz51 Qz4f8 Qz4f2 Qz4ed Qzed9 Qzeda Qz4f3 Qz4f1 Qz4f0 Qz4c Qz4d Qz2e4 Qz152.
Import Qzedb Qz1218 Qzef7.
Definition bank_excludes_record {F}(s:state 64 F) (child rec:word 64):=
exists base cap top,gas_cell s child 8=panSem.Word base /\gas_cell s child 232=panSem.Word cap /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) /\w2n top<=w2n rec /\
(w2n base+32*w2n cap<=w2n rec \/w2n rec+104<=w2n base).
Lemma bank_exclusion_data {F}(x y:state 64 F)child rec:
memory_globals y=memory_globals x ->bank_excludes_record x child rec ->bank_excludes_record y child rec.
Proof. intros Eq (base & cap & top & B & C & T & G);exists base,cap,top;unfold gas_cell in *;rewrite(f_equal fst Eq:memory y=memory x),(f_equal snd Eq:globals y=globals x);auto. Qed.
Theorem opening_bank_excludes_record {F}(s t:state 64 F)parent kind msg fp sp len ret:
mapped s ->empty_word s ->active_child s parent ->continuation_word s ->
has_word s(strlit "kind")kind ->has_word s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\bank_excludes_record t child rec.
Proof.
intros M Em Ev Cur Kind Msg Fp Sp Low Sep Fit Len Room Run.
destruct(frame_open_operand_stack s t parent kind msg fp sp len ret M Em Ev Cur Kind Msg Fp Sp Low Sep Fit Len Room Run)
as(child & rec & base & -> & Active & Rc & (f & top & Fptr & T & Order & Bound) & Below & Bank & End & Ptr & Height & Cap).
exists child,rec;split;[reflexivity|split;[exact Rc|exists base,(n2w 32),top;auto 7]].
Qed.
Lemma room_push_bank_fields {F}(s t:state 64 F)ev base sp cap fp top rv:
mapped s ->frame_record ev ->active_child s ev ->gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->scratchStart<=w2n base ->w2n base+32*w2n cap<=w2n ev ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
scratchStart<=w2n fp ->w2n fp<=w2n top ->w2n top<=w2n ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(function_body guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->globals t=globals s /\gas_cell t ev 8=panSem.Word base /\gas_cell t ev 232=panSem.Word cap.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Low Gap Hi Lo Floor Ordered Top Width E.
assert(D:forall i,List.In i [16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(scalar_frame_access _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(scalar_decl_result _ _ _ s t sp _ (frame_slot_read s ev 16 sp Ev (D 16 ltac:(cbn;auto)) Sp) E)as(u & B & Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(scalar_decl_result _ _ _ x u cap _ (frame_slot_read x ev 232 cap Ev (D 232 ltac:(cbn;auto)) Cap) B)as(v & Body & End).
set(y:=set_var(strlit "cap")(ValWord cap)x)in Body.
assert(K:has_word y(strlit "sp")sp /\has_word y(strlit "cap")cap)by(unfold y,x,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change(evaluate(Seq stack_growth_test after_growth,y)=(Some(panSem.Return rv),v))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(room_growth_skipped y sp cap (proj1 K)(proj2 K) Room)in Body.
assert(Wid:forall a,FLOOKUP(locals y)(strlit "v")=Some a ->N.of_nat(List.length(flatten a))<=4)by(intros a V;apply Width;unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V).
destruct(push_tail_updates_height y v ev base sp cap rv M Fr Ev Base Cap (proj1 K) Gap Room Wid (below_limit_tail y v sp _ (proj1 K) ltac:(lia) Body))as(Gl & New & Capacity & Height).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
unfold gas_cell in *;rewrite Mem,Globals,Gl;auto.
Qed.
End Qz1219.

Module Qz121a.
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
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46c Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qz46d Qz70 Qz4b1 Qz4b3 Qz4b4 Qz466 Qz4b2 Qz464 Qz52 Qz4af Qz45f Qze5 Qz4c Qz4d Qz4b5 Qz38f Qz4ab.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz46 Qz4ad Qz4c2.
Import asm.
Import panLang.
Import Qz4c6 Qz4c7 Qz4c5.
Import Parameters.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6 Qz1a3.
Import Qz5e7 Qz5e8.
Import Qz5e9 Qz6b7 Qz6b8 Qz6ba Qz2f0 Qz5eb Qz22 Qz437.
Import SourceSemantics Parameters.




Import Qz6cb.

Import Qzd8d Qz6de Qz984.
Import Qze80 Qzafd Qz4d6.


Import Qz2ca Qz2c2 Qz2bf Qz2c9 Qz2bb.
Import Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2.
Import Qz2f1 Qz2f3.
Import Qz22 Qz1a2.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz46a Qz490 Qz150 Qz2ff.
Import Qz4ae.
Import Qzda Qz4bd Qz4c0 Qz4c1 Qz2f4 Qz431 Qz3e Qz4bf.
Import Qz4ad Qz4c2.
Import Qz4c6 Qz4c7 Qz4c5.
Import Qz19f.
Import Qz4c8 Qz4c9 Qz5e6.
Import Qz5e7 Qz5e8.
Import Qz6bb.
Import Qz6c0.
Import Qz6c2 Qz6c3.
Import Qz6c6 Qz6c7 Qz6c8 Qz6c4.
Import Qz6c9 Qz6ce Qz6cf Qz6d0 Qz6cd.
Import Qz6cc Qz6d8 Qz6d1 Qz6db Qz6dd Qz5f.
Import Qz4ff Qz484 Qz482 Qz481.
Import Qz60f Qz5f2 Qz2ac Qz4ac Qz1ad Qz52.
Import Qzeaa Qz4ab Qz39b Qzdcc Qzdca.
Import Qz31c Qz322 Qz2a0 Qz321 Qz191 Qz334 Qz9d6 Qzeab Qzd14 Qzeac Qz390 Qz2c8 Qz1a3.
Import Qz162 Qz1c8 Qz4b Qzde8 Qzd6b Qzdf8 Qz73e Qz46c Qzd8a.
Import Qz4b9 Qz4d Qzec8 Qze5 Qz6d7 Qz9e0 Qz46 Qz2b4 Qz469.
Import Qzef7 Qzef9 Qzd91 Qz4b7 Qzeba.
Import Qz1219.
Theorem initialized_preparation_operand_bank input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start preparation s ->lower<=clock s ->
exists child rec,frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\startup_stack s child rec /\bank_excludes_record s child rec.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
destruct(preparation_message_region start s lower M B U P Site Time)as(m & W & Ext);unfold has_word in W,Msg;rewrite Msg in W;injection W as <-.
pose proof(opening_uses_clock op z ret Run)as Tick;pose proof(opening_entry_arenas start op (lower+1) M B U P Open ltac:(lia))as Arena.
pose proof(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body op (strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_open_body op (strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
pose proof Arena as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & Top & _ & Af & As_).
assert(A:frame_arena op)by(exists fp,sp;auto 7).
destruct(open_returns_record op z ret (path_code _ _ (proj1 M) _ _ Open) A Run)as(c & Ret & Fr).
pose proof(path_mapped _ _ _ _ M Open)as Mo.
pose proof(installed_frame_words input ctxt s0 k _ _ op(strlit "evm_empty") D Open ltac:(cbn;auto))as Em.
pose proof(installed_frame_words input ctxt s0 k _ _ s(strlit "evm_empty") D Site ltac:(cbn;auto))as Es.
assert(Room:w2n msg+176<=dimword 64)by(change scratchStart with 2952790016 in Ext;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by lia.
pose proof(returned_frame_open_length op z parent msg fp sp _ ret Mo Ev Arg Fp Sp Order Sep Room (load_cell_word op msg 120) Run)as Len.
pose proof(open_preserves_arenas op z _ Mo Arena Run Logic.I)as Az.
destruct(opened_placed_stack op z parent (n2w 0) msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room (load_cell_word op msg 120) Len Run Az)
as(ch & rec & Ret' & Ac & C & Low & Gap & Stack & _);rewrite Ret in Ret';injection Ret' as <-.
destruct(opening_bank_excludes_record op z parent (n2w 0) msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room (load_cell_word op msg 120) Len Run)
as(c' & r' & Ret2 & Cur2 & Bank);rewrite Ret in Ret2;injection Ret2 as <-;rewrite C in Cur2;injection Cur2 as <-.
exists c,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
split;[|apply(bank_exclusion_data z s c rec);[exact(f_equal (@memory_globals _) End)|exact Bank]].
change(startup_stack(state_frame s)c rec);rewrite End.
split;[exact Ac|split;[exact C|split;[|exact Stack]]].
change(empty_word z);unfold empty_word in *;rewrite <-(f_equal (@globals _ _) End:globals s=globals z);exact Es.
Qed.

Theorem initialized_preparation_stack input ctxt s0 k lower s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start preparation s ->lower<=clock s ->
exists child rec,frame_record child /\scratchStart<=w2n rec /\w2n rec+104<=w2n child /\startup_stack s child rec.
Proof.
intros D start U P At Time;destruct(initialized_preparation_operand_bank input ctxt s0 k lower s D U P At Time)
as(ev & rec & Fr & Lo & Gap & Stack & Bank);exists ev,rec;auto.
Qed.
End Qz121a.

Module Qz121b.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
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
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze61 Qze68 Qze69 Qze6b Qze6c Qze70 Qzced Qz4d1 Qz4da.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qz5f5 Qzd86 Qz4ce Qz3a5 Qz5fa.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qze8f Qzdd2 Qz38f Qzdd4 Qz4c6 Qz9df Qz2e4.
Import Qze7d.
Import Qzeb9 Qze89 Qzebb Qze8e Qz4ab Qz6de Qzdfe.
Import Qzebc Qzebd Qz390 Qzdf8 Qz2a5 Qz2ff Qzd8a.
Import Qzdd5 Qze7a Qzefc Qzf0a Qzf1d Qzf16 Qz843.
Import Qz4c8 Qz352 Qze9a Qze83 Qz9e5.
Import Qzea2 Qzd91.
Import Qz1146 Qz1147 Qzedb Qz6db Qz4ac Qz2f5 ProtectedGlobal.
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
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze61 Qze68 Qze69 Qze6b Qze6c Qze70 Qzced Qz4d1 Qz4da.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qz5f5 Qzd86 Qz4ce Qz3a5 Qz5fa.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qze8f Qzdd2 Qze7a Qz38f Qzdd4 Qz4c6 Qz9df Qz2e4.
Import Qze7d.
Import Qzeb9 Qze89 Qzebb Qze8e Qz4ab Qz6de Qzdfe.
Import Qzebc Qzebd Qz390 Qzdf8 Qz2a5 Qz2ff Qzd8a.
Import Qzec6.
Import Qz1149.
Import Qz1146 Qz1147 Qzedb Qz6db Qz4ac Qz2f5 ProtectedGlobal.

Import Qz114a.
Import Qz11e2 Qz11e3 Qz11da Qz11d3.
Import Qz11e4 Qz11e7.
Import Qz11e9.
Import Qz11ee Qz2cd Qz468 Qz121a.
Theorem system_child_preparation_fields_gas input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached(function_body guestFn_process_unchecked_system_transaction)sys process_child_tail s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->message_warm_handle s child msg ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
exists raised finish,journal_child_exit raised s finish t (ValWord child) /\(if raised then cell_nat s child 64<3000 else
(forall operand,has_word sys(strlit "target")operand ->gas_cell s msg 104=Word operand ->
gas_cell finish child 112=Word msg /\gas_cell finish msg 136=Word(n2w 0) /\(gas_cell finish msg 168=Word(n2w 1) \/(gas_cell finish msg 104=Word operand /\memory finish operand=memory s operand))) /\(forall rec,singleton_root s child rec ->singleton_root finish child rec) /\exists fee,(fee=0 \/fee=100 \/fee=3000) /\cell_nat finish child 64+fee=cell_nat s child 64 /\gas_cell finish child 192=gas_cell s child 192).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(journal_child_preparation_path s t (ValWord child)(proj1 M) Run)as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit)].
{ exists false,s;split;[exact Skip|split].
{ intros operand _ Code;destruct Inputs as(ptr & _ & _ & _ & _ & _ & Flag & _);exact(conj Link(conj Flag(or_intror(conj Code eq_refl)))). }
split;[auto|];exists 0;split;[now left|split;[lia|reflexivity]]. }
exists raised,finish;split;[exact Exit|].
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr & B & rec & G & E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:gas_cell depth child 112=Word msg)by(unfold gas_cell;rewrite Mem;exact Link).
assert(Env:empty_message depth msg te)by(unfold empty_message,gas_cell in *;now rewrite Mem).
assert(Args:system_recipient_inputs depth msg bs)by(unfold system_recipient_inputs,gas_cell in *;now rewrite Mem).
pose proof Group as(hp & old & fresh & warm & H & Al & Hi & _).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold heap_ptr_at;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite <-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(frame_message_tables s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec & Ev & _);pose proof Env as(Sized & _ & Te & Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ev Dom K Te Zero PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:leaf_table_slot dispatch child 112 msg)by(change(leaf_table_slot(state_frame dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:system_recipient_inputs dispatch msg bs)by(change(system_recipient_inputs(state_frame dispatch)msg bs);now rewrite Frame).
assert(Ge:active_message_tables dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(active_message_tables(state_frame dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg);unfold message_warm_handle,gas_cell in *;now rewrite Mem,Gl. }
assert(Cells:handler_frame_cells child)by(apply constructor_cells;rewrite <-(proj2 Me);apply(scalar_frame_access dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':unpaired_releases_from Qz1d.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words Qz1d.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:forall f,f=168 \/f=176 ->dispatch_order dispatch(child+n2w f)%w).
{ intros f Choice;apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
pose proof(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))as From.
assert(Orders:forall j,List.In j [64;192] ->dispatch_order dispatch(child+n2w j)%w).
{ intros j J;apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At).
destruct J as[<-|[<-|[]]];rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
pose proof(system_dispatch_gas_result input ctxt s0 k sys dispatch ended raised val lower child bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord 168(or_introl eq_refl)) Orders Eval)
as Result.
assert(In:memory dispatch=memory s)by(exact(eq_trans (f_equal (@memory _ _) Frame)Mem)).
assert(Out:memory finish=memory ended)by exact(f_equal (@memory _ _) End).
destruct raised.
{ change(cell_nat dispatch child 64<3000)in Result;unfold cell_nat,gas_cell in *;now rewrite <-In. }
destruct Result as(fee & C & Paid & Spill).
split.
{ intros operand Target Code.
assert(O:dispatch_order dispatch(child+n2w 112)%w).
{ apply(opened_slot_order_at_dispatch start s depth dispatch lower child _ M0 (declaration_base _ _ _ D) U' P' (reached_trans _ _ _ _ _ _ Root Prep) ltac:(lia) Layout Visit Eq At);rewrite frame_slot_offset by(pose proof(proj1 Cells);lia);lia. }
assert(Gas:gas_cell dispatch msg 104=Word operand)by(unfold gas_cell;rewrite In;exact Code).
destruct(system_dispatch_startup_words input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) O Eval)as(Lk & Fg & Addr).
pose proof(system_dispatch_startup_operand input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first operand D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) O Eval Target Gas)as Val.
destruct InputsE as(ptr & _ & _ & _ & _ & _ & Fl & _).
unfold gas_cell in *;rewrite Out;split;[exact Lk|split;[now rewrite Fg|]].
destruct Addr as[Dis|A];[now left|];destruct Val as[Dis|V];[now left|right;rewrite A,Gas,V,In;auto]. }
split.
{ intros rec (Es & Cr & Tag).
assert(Pr:reached Qz1d.entry_call start preparation s)by exact(reached_trans _ _ _ _ _ _ Root Prep).
destruct(initialized_preparation_stack input ctxt s0 k lower s D U' P' Pr ltac:(lia))as(ch & rc & _ & Low & Gap & Stack).
destruct Stack as(Ec & Cc & _);unfold active_child in *;rewrite Es in Ec;injection Ec as <-;rewrite Cr in Cc;injection Cc as <-.
set(y:=(rec+n2w 16)%w).
assert(Y:w2n y=w2n rec+16)by(unfold y;rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);reflexivity).
assert(O:dispatch_order dispatch y)by(exact(opened_record_order_at_dispatch start s depth dispatch lower child rec y M0 (declaration_base _ _ _ D) U' P' Pr ltac:(lia) Layout Visit Eq At Cr ltac:(lia))).
pose proof(system_dispatch_record_word input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first y D Sys (reached_trans _ _ _ _ _ _ Child From) U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor (Ord _ (or_introl eq_refl)) ltac:(lia) O Eval)as Held.
split;[rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) PrepRun),Gl;exact Es|split].
- rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj2 depth_frame_keys) depth finish _ (proj1 Md) PrepRun),Gl;exact Cr.
- unfold gas_cell;change(memory finish y=Word(n2w 0));rewrite Out,Held,In;exact Tag. }
exists fee;split;[exact C|split];unfold cell_nat,gas_cell in *;now rewrite Out,<-In.
Qed.
End Qz121b.

Module Qz121c.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Qz7f Qzdb Qz2cd Qz468 Qz84d.
Open Scope N_scope.
Lemma singleton_reflected_weight {F}(s:state 64 F) child rec:
singleton_root s child rec ->reflected_potential 1 s=Some(cell_nat s child 64+cell_nat s child 192+1+runnable_bit s child rec).
Proof.
intros(E & C & K);assert(Ch:spill_chain s child rec [(child,rec)])by(now constructor).
unfold reflected_potential,active_pointer;rewrite E,C;cbn [ValWord];rewrite(read_frames_complete _ _ _ _ Ch 1 ltac:(reflexivity));cbn [option_map];rewrite metered_value_eq;cbn[chain_weight List.fold_right];unfold frame_weight;cbn;now rewrite N.add_0_r.
Qed.
Lemma singleton_paid_debit {F}(s t:state 64 F)child rec initial fee:
singleton_root t child rec ->gas_cell s child 64=panSem.Word(n2w initial) ->initial<dimword 64 ->
gas_cell s child 192=panSem.Word(n2w 0) ->cell_nat t child 64+fee=cell_nat s child 64 ->
gas_cell t child 192=gas_cell s child 192 ->
exists value,reflected_potential 1 t=Some value /\initial+1<=value+fee<=initial+2.
Proof.
intros Root R Fit S Paid Spill;
pose proof(singleton_reflected_weight t child rec Root)as Pot;rewrite Pot;eexists;split;[reflexivity|].
unfold cell_nat in *;rewrite R,w2n_n2w,N.mod_small in Paid by exact Fit;rewrite Spill,S;change(w2n(n2w 0:word 64))with 0.
unfold runnable_bit;destruct(_ && _)%bool;lia.
Qed.
End Qz121c.

Module Qz121d.
Import Qze77.
Import Qzde9 Qzd6b.
Import Qz9df.
Import Qz159.
Import Qz2a3 Qz4d0.
Import Qz9ec.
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
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze61 Qze68 Qze69 Qze6b Qze6c Qze70 Qzced Qz4d1 Qz4da.
Import Qzdc9 Qzdcb Qze71 Qze74 Qze75 Qz5f5 Qzd86 Qz4ce Qz3a5 Qz5fa.
Import Qze8a Qze8d Qz4b9 Qz9e0 Qz9e1 Qzdca.
Import Qzdfe.
Import Qze89.
Import Qz1138.
Import Qz1142 Qz1141 Qz468 Qz84d.
Import Qz4ae Qz1143 Qz121b Qz2d4 Qz2cd Qz121c Qzebc.
Definition prepared_system_message {F}(sys last:state 64 F) frame msg:=
exists post target,reached(function_body guestFn_process_unchecked_system_transaction)sys prepared post /\evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) /\
has_word sys(strlit "target")target /\w2n target<scratchStart /\w2n msg+176<=scratchStart /\gas_cell post frame 112=Word msg /\gas_cell post msg 136=Word(n2w 0) /\
(gas_cell post msg 168=Word(n2w 1) \/(gas_cell post msg 104=Word target /\memory post target=memory sys target)).
Theorem returning_system_prepared_meter input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->lower<=clock fin ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->prepared_block_tables sys bs pl rows n bo arr ->
w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->
exists after last frame msg rec gas,
reached (function_body guestFn_process_unchecked_system_transaction)sys preparation after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
gas_cell after frame 112=Word msg /\singleton_root after frame rec /\frame_memory_budget after frame /\gas_cell after frame 64=Word(n2w 30000000) /\
gas_cell after frame 192=Word(n2w 0) /\reflected_potential 1 after=Some gas /\30000001<=gas<=30000002 /\
exists finish fee value,journal_child_exit false after finish last (ValWord frame) /\(fee=0 \/fee=100 \/fee=3000) /\singleton_root finish frame rec /\reflected_potential 1 finish=Some value /\30000001<=value+fee<=30000002 /\spendable finish frame+fee=30000000 /\(forall post,reached (function_body guestFn_process_unchecked_system_transaction)sys prepared post ->
singleton_root post frame rec /\spendable post frame+fee=30000000) /\prepared_system_message sys last frame msg.
Proof.
intros D start At U P Cut Run Base Bs Init Floor Lo.
destruct(returning_system_process_gas input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Floor Lo)
as(en & mid & frame & msg & te & before & returned & out & tx & log & builder & target & Paid & Target & Operand & Code & Low & High & Site & Body & Name & Empty & Order & G & (fence & first & Warm) & Inputs & I & Out & Frame & _).
assert(Un:unpaired_releases_from Qz1d.entry_call start (lower+1))by(intros p x f args b ls sh C S A E B;exact(U p x f args b ls sh C S A E ltac:(lia))).
assert(Pn:saved_pair_words Qz1d.entry_call start (lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
pose proof(reached_return_time _ _ _ _ Site)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(active_process_open input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder D Un Pn (reached_trans _ _ _ _ _ _ At Site) Name Empty G Body ltac:(lia))
as(after & last & Tail & Exec & Ch & Layout & Packet & Link & Env & Active & h & Prefix & Handle).
assert(Room:w2n msg+176<=w2n h)by(exact(message_before_frame en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)).
pose proof(frame_message_tables en after bs pl rows n bo arr tx log builder msg fence first h h Warm Prefix)as Wa.
pose proof(system_recipient_inputs_frame en after msg bs h h Inputs Prefix Room)as ArgsA.
destruct Prefix as[Hp Hp1 Al Span B T Dom Byte Keep].
assert(PaidA:gas_cell after msg 40=Word(n2w 30000000)).
{ unfold gas_cell;rewrite Keep;[exact Paid|rewrite frame_slot_offset;pose proof(w2n_lt h);lia]. }
pose proof(reached_trans _ _ _ _ _ _ Site Tail)as Child.
assert(Prep:reached(function_body guestFn_process_unchecked_system_transaction)sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(reached_return_time _ _ _ _ Child)as End;rewrite Run,Exec in End;cbn[snd]in End.
destruct(initialized_preparation_meter input ctxt s0 k after frame lower D Un Pn (reached_trans _ _ _ _ _ _ At Prep) ltac:(pose proof(evaluate_clock _ _ _ _ Exec);lia) (proj1(proj2 Layout)))
as(m & rec & g & Fund & Msg & Root & Zero & Left & Spill & Iff & value & Pot & Rate).
rewrite Link in Msg;injection Msg as <-;change(gas_cell after msg 40=Word g)in Fund;rewrite PaidA in Fund;injection Fund as <-.
exists after,last,frame,msg,rec,value;split;[exact Prep|split;[exact Exec|split;[exact Link|split;[exact Root|split;[apply(proj1 Iff);vm_compute;discriminate|]]]]].
split;[exact Left|split;[exact Spill|split;[exact Pot|split;[exact Rate|]]]].
destruct(system_child_preparation_fields_gas input ctxt s0 k sys after last lower frame msg te bs pl rows n bo arr tx log builder fence first D At Child U P ltac:(rewrite Run;exact Cut) Layout Link Env ArgsA Wa (proj1 Order)(proj2 Order)(Handle fence first Warm) Exec)as(raised & finish & Exit & Normal).
destruct raised.
{ change(cell_nat after frame 64<3000)in Normal;unfold cell_nat in Normal;rewrite Left in Normal;vm_compute in Normal;discriminate. }
destruct Normal as(Startup & Preserved & fee & F & Pay & S).
pose proof(Preserved rec Root)as Rt.
destruct(singleton_paid_debit after finish frame rec 30000000 fee Rt Left ltac:(change(30000000<18446744073709551616);lia) Spill Pay S)as(v & Pval & Total).
assert(Balance:spendable finish frame+fee=30000000).
{ unfold spendable;unfold cell_nat in *;rewrite Left in Pay;rewrite S,Spill;change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 30000000:word 64))with 30000000 in Pay;lia. }
exists finish,fee,v;split;[exact Exit|split;[exact F|split;[exact Rt|split;[exact Pval|split;[exact Total|split;[exact Balance|]]]]]].
destruct Exit as(u & Path & Same & Up).
split.
{ intros post Visit;
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(u=post)by(exact(unique_system_prepared sys u post (path_code _ _ (proj1 M) _ _ At) (reached_trans _ _ _ _ _ _ Child Path) Visit));subst u.
split;[exact(singleton_root_frame finish post frame rec Same Rt)|].
unfold spendable,cell_nat,gas_cell;rewrite(f_equal fst Same:memory post=memory finish);exact Balance. }
destruct(Startup target Target ltac:(unfold gas_cell;rewrite Keep;[exact Code|rewrite frame_slot_offset;pose proof(w2n_lt h);lia]))as(Lm & Flg & Miss).
assert(Heap:w2n bs<=w2n h). { pose proof G as(h0 & old & fresh & Ptr & _ & _ & Fit & FitTx & _);unfold heap_ptr_at in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as <-;lia. }
exists u,target;split;[exact(reached_trans _ _ _ _ _ _ Child Path)|split;[exact Up|split;[exact Target|split;[pose proof Warm as(hh & _o & _f & _w & Hw & _ & Bound & _);unfold heap_ptr_at in Hp,Hw;rewrite Hp in Hw;injection Hw as <-;change(w2n h<=scratchStart)in Bound;lia|split;[exact(proj1 Empty)|]]]]].
assert(Mu:memory u=memory finish)by exact(f_equal fst Same).
unfold gas_cell in *;rewrite Mu;split;[exact Lm|split;[exact Flg|]].
destruct Miss as[Dis|(Addr & Word)];[now left|right;split;[exact Addr|rewrite Word,Keep;[exact Operand|lia]]].
Qed.
End Qz121d.

Module Qz121e.
Import Qze77.
Import Qzd6b.
Import Qz9df Qz2a3 Qz5f5.
Import Qze70 Qzced.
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
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05 Qz684.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze78 Qzd5c Qzd46 Qzce6 Qzce4 Qzcdb.
Import Qz4b9 Qz9e0 Qz9e1 Qzdc9.
Import Qzdfe.
Import Qze89.
Import Qz1130 Qzaf0.
Import Qz121d Qz1142 Qz1141 Qz468 Qz84d Qzebc Qz2d4.
Theorem first_beacon_preparation_potential input ctxt s0 k sys end_ rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),end_) ->
lower<=clock end_ ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists b first after last frame msg rec gas,
reached Qz1d.entry_call start beacon_call_site b /\reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
(first=sys \/after_system_return beacon_args b after_beacon first sys) /\state_frame first=state_frame b /\(exists fin ret,evaluate(function_body guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) /\lower<=clock fin) /\
reached (function_body guestFn_process_unchecked_system_transaction)first preparation after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
gas_cell after frame 112=Word msg /\singleton_root after frame rec /\frame_memory_budget after frame /\gas_cell after frame 64=Word(n2w 30000000) /\
gas_cell after frame 192=Word(n2w 0) /\reflected_potential 1 after=Some gas /\30000001<=gas<=30000002 /\
exists finish fee value,journal_child_exit false after finish last (ValWord frame) /\(fee=0 \/fee=100 \/fee=3000) /\singleton_root finish frame rec /\reflected_potential 1 finish=Some value /\30000001<=value+fee<=30000002 /\spendable finish frame+fee=30000000 /\(forall post,reached (function_body guestFn_process_unchecked_system_transaction)first prepared post ->
singleton_root post frame rec /\spendable post frame+fee=30000000) /\prepared_system_message first last frame msg.
Proof.
intros D start Root R Cut U P.
pose proof(evaluate_clock _ _ _ _ R)as Time.
destruct(initialized_beacon_block_instances input ctxt s0 k sys lower D Root ltac:(lia) U P)
as(b & first & bo & arr & pl & rows & n & bs & At & First & Frame & Phase & Journal & Input & KeyLo & Group).
assert(Returned:exists fin ret,evaluate(function_body guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) /\lower<=clock fin).
{ destruct Phase as[->|(ret & fin & tail & Run & _ & Eq & _ & Site)];[exists end_,rv;auto|].
exists fin,ret;split;[exact Run|pose proof(path_clock_bound _ _ _ _ Site);lia]. }
destruct Returned as(fin & ret & Run & Past).
pose proof Input as(_ & Bs & Lo & Fit & Rlo & Rhi & _).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(state_frame first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct Journal as(hp & key & journal & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & _ & Owner & Slot & Floor & _).
rewrite B in Owner;injection Owner as <-.
destruct(returning_system_prepared_meter input ctxt s0 k first fin lower bs pl rows n bo arr ret D (reached_trans _ _ _ _ _ _ At First) U P Past Run ltac:(lia) B Group Floor KeyLo)
as(after & last & frame & msg & rec & gas & Fields).
exists b,first,after,last,frame,msg,rec,gas;split;[exact At|split;[exact First|split;[exact Phase|split;[exact Frame|split;[exists fin,ret;auto|exact Fields]]]]].
Qed.
End Qz121e.

Module Qz121f.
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
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz93c Qz4ae.
Import Qz4ab Qz73e Qz60f Qz865.
Import Qzed0 Qzd8e Qz121c Qz469 Qz2c8 Qz322 Qz191 Qz2a0 Qze5 Qz46 Qz2e4 Qz2cd Qz2d4 Qz84d.
Theorem prepared_quiet_driver_budget {F}(post launch en mid head:state 64 F) ev rec ret fee budget:
mapped post ->empty_word launch ->mapped launch ->frame_record ev ->w2n rec+104<=w2n ev ->singleton_root post ev rec ->
spendable post ev+fee=budget ->caller_path(before_call "frame_start")process_launch_tail launch prepared post ->
quiet_system_message launch ev ->state_frame en=state_frame launch ->evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return ret),mid) ->
state_frame head=state_frame mid -> singleton_root head ev rec /\spendable head ev+fee<=budget /\
exists n,reflected_potential 1 head=Some n /\n+fee<=budget+2.
Proof.
intros M Empty Ml Fr Gap Root Balance Path Q Entry Run Finish.
destruct Root as(Ev & Cur & Tag);destruct(before_mark_state _ _ _ _ _ Path)as(z & Prefix & Data).
destruct(snapshot_effect _ _ _ (proj1 M) Cur Prefix)as(Gl & Keep).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_ & R & _);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Le:memory_globals launch=memory_globals z)by exact(eq_sym Data).
assert(G:globals launch=globals post)by(exact(eq_trans (f_equal snd Le)Gl)).
assert(Mem:forall a,a<>(rec+n2w 24)%w ->memory launch a=memory post a)by(intros a H;rewrite(f_equal fst Le:memory launch=memory z);exact(Keep a H)).
assert(RootL:singleton_root launch ev rec).
{ unfold singleton_root;rewrite G;split;[exact Ev|split;[exact Cur|unfold gas_cell;rewrite Mem;[exact Tag|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]]]. }
assert(Cap:spendable launch ev=spendable post ev).
{ unfold spendable,cell_nat,gas_cell;rewrite !Mem;try reflexivity;intros Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert(Initial:Qz350.root_credit launch ev rec (budget-fee)).
{ destruct RootL as(E & C & T);split;[exact(conj E(conj C(spill_root launch ev rec T)))|lia]. }
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ml).
assert(Em:empty_word en)by(change(empty_word(state_frame en));rewrite Entry;exact Empty).
assert(Geo:separated_records ev rec [])by(split;[exact Fr|split;[exact Gap|intros f H;inversion H]]).
assert(Credit:Qz350.root_credit mid ev rec (budget-fee)).
{ refine(frame_start_root_credit en mid ev rec ret _ Me Em Geo _ Run).
intros x z0 r Frame Done Body.
apply(root_credit_frame launch z0 ev rec _);[|exact Initial].
apply(quiet_prologue_data launch x z0 ev r Ml (proj1 RootL) Q (eq_trans Frame Entry));[intros ->;exact Done|exact Body]. }
destruct(root_credit_frame mid head ev rec _ (f_equal (@memory_globals F) Finish) Credit)as((Eh & Ch & Chain) & Bound).
inversion Chain;subst;try match goal with H:spill_chain _ _ _ [] |- _=>inversion H end.
assert(Single:singleton_root head ev rec)by(repeat split;assumption).
split;[exact Single|split;[lia|]].
rewrite(singleton_reflected_weight head ev rec Single);eexists;split;[reflexivity|].
unfold spendable in *;unfold runnable_bit;destruct(_ && _)%bool;lia.
Qed.

Theorem prepared_quiet_driver_credit {F}(post launch en mid head:state 64 F) ev rec ret fee:
mapped post ->empty_word launch ->mapped launch ->frame_record ev ->w2n rec+104<=w2n ev ->singleton_root post ev rec ->
spendable post ev+fee=30000000 ->caller_path(before_call "frame_start")process_launch_tail launch prepared post ->
quiet_system_message launch ev ->state_frame en=state_frame launch ->evaluate(function_body guestFn_frame_start,en)=(Some(panSem.Return ret),mid) ->
state_frame head=state_frame mid -> singleton_root head ev rec /\spendable head ev+fee<=30000000 /\
exists n,reflected_potential 1 head=Some n /\n+fee<=30000002.
Proof. exact(prepared_quiet_driver_budget post launch en mid head ev rec ret fee 30000000). Qed.
End Qz121f.

Module Qz1220.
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
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz2b2 Qz46.
Import Qz2e5 Qz2ef Qz2ed Qz2ee Qz2df Qz1bf Qz51 Qz50 Qz2f0.
Import Qz2f1 Qz2f3.
Local Opaque evaluate.
Import Qz34f Qz350 Qz2a3 Qz322 Qz8c Qz34e Qz1c8 Qz19d Qz1d.
Import SourceSemantics.
Import Qz22 Qz1a2.
Import Qz2f5 Qz352 Qz2b8 Qz2b7 Qz461 Qz31f Qz45b.
Import Qz463 Qz467 Qz350 Qz2f0 Qz34f Qz462 Qz451.
Import Qz468 Qz93c Qz4ae.
Import Qz4ab Qz73e Qz60f Qz865.
Import Qzed0 Qzd8e Qz121c Qz469 Qz2c8 Qz322 Qz191 Qz2a0 Qze5 Qz46 Qz2e4 Qz2cd Qz2d4 Qz84d.
Import Qzaf0.
Import Parameters.
Lemma snapshot_quiet_message {F}(post launch:state 64 F) child rec msg target:
code post=guest_table ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->w2n child+280<=dimword 64 ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->
caller_path(before_call "frame_start")process_launch_tail launch prepared post ->
gas_cell post child 112=panSem.Word msg ->gas_cell post msg 136=panSem.Word(n2w 0) ->
(gas_cell post msg 168=panSem.Word(n2w 1) \/gas_cell post msg 104=panSem.Word target) ->
(memory launch target=memory post target ->installed_index_miss launch target) ->quiet_system_message launch child.
Proof.
intros C Cur Low Gap Room Ext Ptr Path Link Flag Choices Test.
destruct(before_mark_state _ _ _ _ _ Path)as(z & Prefix & Data);destruct(snapshot_effect _ _ _ C Cur Prefix)as(_ & Keep).
assert(ML:memory launch=memory z)by(exact(eq_sym(f_equal fst Data))).
assert(Addr:w2n(rec+n2w 24)%w=w2n rec+24)by(apply frame_slot_offset;lia).
assert(Heap:forall a,w2n a<scratchStart ->memory launch a=memory post a)by(intros a A;rewrite ML;apply Keep;intro Bad;apply(f_equal w2n)in Bad;lia).
assert(H:forall i,i<=168 ->gas_cell launch msg i=gas_cell post msg i).
{ intros i I;unfold gas_cell;apply Heap;rewrite frame_slot_offset by lia;lia. }
assert(L:gas_cell launch child 112=panSem.Word msg).
{ unfold gas_cell;rewrite ML,Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by lia;lia]. }
destruct Choices as[Dis|Code].
- destruct(gas_cell launch msg 104)as[w]eqn:A;exists msg,w;split;[exact L|split;[now rewrite H by lia|split;[exact A|right;right;now rewrite H by lia]]].
- exists msg,target;split;[exact L|split;[now rewrite H by lia|split;[now rewrite H by lia|right;left;exact(Test(Heap target Ptr))]]].
Qed.
End Qz1220.

Module Qz1221.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d.

Import Qz2f4 Qz46c.
Import Qz10dd Qz46b.
Import Qz112d Qz1d Qzce4 Qzcdb Qz99b.
Import Qz10de.
Import Qz38f Qz2a3.
Import Qz1143 Qz34f.
Lemma unique_system_site_outside {F} outside mark p(sys s t:state 64 F):
forallb(excluded_entry mark outside)(functions guestAst)=true ->
forallb(excluded_entry (fun q=>negb(separated mark outside q))(outside_names above_system))(functions guestAst)=true ->
excludes_site(fun q=>negb(separated mark outside q))(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true ->mark p=true ->
code sys=guest_table ->reached(function_body guestFn_process_unchecked_system_transaction)sys p s ->
reached(function_body guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=function_body guestFn_process_unchecked_system_transaction)in *.
assert(Safe:forall q u,reached root sys q u ->separated mark outside q=true).
{ intros q u At;pose proof(excluded_reach (fun q=>negb(separated mark outside q)) (outside_names above_system) Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn [excludes_site];rewrite Hit;reflexivity).
exact(proj2(focused_unique mark outside Closed root sys p s
(marked_focused mark outside Closed root sys p s C Safe A Live) Hit C p t
(marked_focused mark outside Closed root sys p t C Safe B Live) Hit)).
Qed.
Definition driver_mark(p:prog 64):=match p with Dec k One (panLang.Const _) (Seq (While _ (Dec d One _ (Seq (If _ _ _) _))) _) => bool_decide(k=strlit "go") && bool_decide(d=strlit "done")|_=>false end.
Definition outside_driver:=outside_names(map strlit ["run_frames";"process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++above_system).
Example driver_unique_tables:
forallb(excluded_entry driver_mark outside_driver)(functions guestAst)=true /\
forallb(excluded_entry (fun q=>negb(separated driver_mark outside_driver q))(outside_names above_system))(functions guestAst)=true /\
excludes_site(fun q=>negb(separated driver_mark outside_driver q))(outside_names above_system)(function_body guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem unique_system_driver {F}(sys s t:state 64 F):
code sys=guest_table ->reached(function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_run_frames) s ->
reached(function_body guestFn_process_unchecked_system_transaction)sys (function_body guestFn_run_frames) t ->s=t.
Proof. destruct driver_unique_tables as(A & B & C);exact(unique_system_site_outside outside_driver driver_mark (function_body guestFn_run_frames) sys s t A B C eq_refl). Qed.
End Qz1221.

Module Qz1222.
Import Qze77 Qzd8a Qz2b2 Qzd8e.
Import Qzd6b.
Import Qz9df Qz2a3 Qz5f5.
Import Qze70 Qzced.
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
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qz9ec Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import alignment.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd66 Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qza12 Qz196 Qze60 Qz995 Qz9b6 Qz9c0 Qz9be Qzd05.
Import Qze61 Qzae6 Qzcf9 Qz9b7 Qz9b5.
Import Qze62 Qze65 Qzde7 Qze66.
Import Qze67 Qze78 Qzd5c Qzd46 Qzce6 Qzce4 Qzcdb.
Import Qz4b9 Qz9e0 Qz9e1 Qzdc9.
Import Qzdfe.
Import Qze89.
Import Qzaf0.
Import Qz121d Qz1142 Qz1141 Qzebc.
Import Qz121e Qz121f Qz1220 Qzec9 Qz322 Qz2c8 Qz469 Qz684 Qz2f0 Qzed1 Qz1130 Qz2d4 Qz84d Qz2f3 Qz468 Qze5 Qz248.
Theorem first_beacon_funded_driver input ctxt s0 k sys end_ rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),end_) ->
lower<=clock end_ ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists b first head done_ ret frame rec fee n,reached Qz1d.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\(first=sys \/clock sys<clock first) /\reached(function_body guestFn_process_unchecked_system_transaction)first driver head /\
evaluate(driver,head)=(Some(panSem.Return ret),done_) /\singleton_root head frame rec /\(fee=0 \/fee=100 \/fee=3000) /\
spendable head frame+fee<=30000000 /\reflected_potential 1 head=Some n /\n+fee<=30000002 /\funded_root head.
Proof.
intros D start Sys Run Cut U P.
destruct(first_beacon_preparation_potential input ctxt s0 k sys end_ rv lower D Sys Run Cut U P)
as(b & first & after & last & frame & msg & rec & gas & At & First & Phase & Frame & (fin & rv0 & Exec & Time) & Prep & Child & _ & _ & _ & _ & _ & _ & _ &
finish & fee & value & _ & Fee & _ & _ & _ & _ & Paid & post & target & Post & Up & Target & Ptr & MsgFit & Link & Flag & Choice).
pose proof(reached_trans _ _ _ _ _ _ At First)as System;pose proof(reached_trans _ _ _ _ _ _ System Post)as Rp.
destruct(Paid post Post)as(Root & Balance).
destruct(checked_prefix_path _ _ _ _ root_frame_launch_path _ _ _ _ _ (reached_root prepared post) Up)as(launch & launch_exit & Path & Go & _ & End).
pose proof(reached_trans _ _ _ _ _ _ Rp Go)as Ru.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Rp)as Mp;pose proof(path_mapped _ _ _ _ M Ru)as Ms.
destruct(before_mark_state _ _ _ _ _ Path)as(z & Prefix & Data).
destruct(snapshot_effect _ _ _ (proj1 Mp)(proj1(proj2 Root))Prefix)as(G & _).
assert(Gl:globals launch=globals post)by(exact(eq_trans(eq_sym(f_equal snd Data))G)).
assert(Ev:active_child launch frame)by(unfold active_child;rewrite Gl;exact(proj1 Root)).
assert(Cur:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gl;exact(proj1(proj2 Root))).
assert(U':unpaired_releases_from Qz1d.entry_call start(lower+1))by(intros p a f args q ls sh Pair R Here Enter T Aren;exact(U p a f args q ls sh Pair R Here Enter ltac:(lia) Aren)).
assert(P':saved_pair_words Qz1d.entry_call start(lower+1))by(intros tag a sp fp R T;exact(P tag a sp fp R ltac:(lia))).
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ Post Go))as Tu;rewrite Exec,End in Tu;cbn[snd]in Tu.
destruct(initialized_launch_record input ctxt s0 k lower launch frame D U' P' Ru ltac:(pose proof(evaluate_clock _ _ _ _ End);lia) Ev)as(rc & Fr & Cr & Low & Gap).
rewrite Cur in Cr;injection Cr as <-.
assert(Room:w2n frame+280<=dimword 64)by(pose proof(proj1(proj2 Fr))as Top;change(w2n frame+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(Q:quiet_system_message launch frame).
{ destruct Choice as[Disabled|(Address & Kept)].
- destruct(before_mark_state _ _ _ _ _ Path)as(u & Step & EndU);destruct(snapshot_effect _ _ _ (proj1 Mp)(proj1(proj2 Root))Step)as(_ & Keep).
assert(L:forall i,i<=168 ->gas_cell launch msg i=gas_cell post msg i).
{ intros i I;unfold gas_cell;rewrite <- (f_equal fst EndU:memory u=memory launch);apply Keep;intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by lia;lia. }
assert(Cell:gas_cell launch frame 112=Word msg).
{ unfold gas_cell;rewrite <- (f_equal fst EndU:memory u=memory launch),Keep;[exact Link|intro Bad;apply(f_equal w2n)in Bad;rewrite !frame_slot_offset in Bad by lia;lia]. }
destruct(gas_cell launch msg 104)as[w]eqn:A;exists msg,w;split;[exact Cell|split;[rewrite L by lia;exact Flag|split;[exact A|right;right;rewrite L by lia;exact Disabled]]].
- apply(snapshot_quiet_message post launch frame rec msg target (proj1 Mp)(proj1(proj2 Root)) Low Gap Room MsgFit Ptr Path Link Flag (or_intror Address)).
intros Same;apply(first_beacon_operand_frame input ctxt s0 k first lower target b D At First Frame Target ltac:(pose proof(evaluate_clock _ _ _ _ Exec);lia) U P process_launch_tail launch Ru);now rewrite Same,Kept. }
destruct(returning_sequence start_call driver_tail launch launch_exit _ eq_refl End)as(next & Call & Tail).
destruct(returning_local_call launch next None _ _ Call)as(p & ls & sh & startup_ret & mid & Ent & Body & FrameEnd & _).
assert(Fn:FLOOKUP guest_table(strlit "frame_start")=Some([],(function_body guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock launch))in *.
assert(Ren:reached process_launch_tail launch (function_body guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached process_launch_tail launch driver_tail next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(returning_sequence drive (panLang.Return(Var Local(strlit "child")))next launch_exit _ eq_refl Tail)as(back & Drive & Ret).
destruct(returning_local_call next back None _ _ Drive)as(q & ds & rt & out & driver_end & Enter & Dr & Exit & _).
assert(Fd:FLOOKUP guest_table(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws & As & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mn) Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in *.
assert(Rhead:reached process_launch_tail launch driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
pose proof(installed_frame_words input ctxt s0 k _ _ launch(strlit "evm_empty") D Ru ltac:(cbn;auto))as Empty.
destruct(prepared_quiet_driver_credit post launch en mid head frame rec _ fee Mp Empty Ms Fr Gap Root Balance Path Q eq_refl Body FrameEnd)as(Rh & Budget & n & Pot & Max).
assert(Order:first=sys \/clock sys<clock first).
{ destruct Phase as[Eq|(r0 & f0 & t0 & Run0 & _ & T0 & _ & Later)];[now left|right].
pose proof(path_clock_bound _ _ _ _ Later)as C0.
pose proof(reached_return_time _ _ _ _ (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Post Go) Rhead))as C1.
change(evaluate(function_body guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return r0),f0))in Run0;rewrite Run0,Dr in C1;cbn [snd] in C1.
pose proof(evaluate_clock _ _ _ _ Dr)as C2.
pose proof(path_clock_bound _ _ _ _ (reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Post Go) Step))as C3.
destruct Enter as(_ & _ & _ & Nz);
assert(Ch:clock head=clock next-1)by reflexivity;lia. }
exists b,first,head,driver_end,out,frame,rec,fee,n;split;[exact At|split;[exact First|split;[exact Order|split;[exact(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Post Go) Rhead)|split;[exact Dr|split;[exact Rh|split;[exact Fee|split;[exact Budget|split;[exact Pot|split;[exact Max|]]]]]]]]]].
destruct Rh as(Eh & Ch & Kind);exists frame,rec;split;[exact Eh|split;[exact Ch|split;[exact Kind|unfold spendable in Budget;lia]]].
Qed.

Import Qz1221.
Theorem first_beacon_driver_entries input ctxt s0 k sys end_ rv lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),end_) ->
lower<=clock end_ ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists b first frame rec fee n,reached Qz1d.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\ (first=sys \/clock sys<clock first) /\ (fee=0 \/fee=100 \/fee=3000) /\
(exists head,reached(function_body guestFn_process_unchecked_system_transaction)first driver head) /\
forall h,reached(function_body guestFn_process_unchecked_system_transaction)first driver h ->
singleton_root h frame rec /\ spendable h frame+fee<=30000000 /\reflected_potential 1 h=Some n /\n+fee<=30000002 /\funded_root h.
Proof.
intros D start Sys Run Cut U P.
destruct(first_beacon_funded_driver input ctxt s0 k sys end_ rv lower D Sys Run Cut U P)
as(b & first & head & done_ & ret & frame & rec & fee & n & At & First & Order & Head & Dr & Root & Fee & Paid & Pot & Max & Fund).
exists b,first,frame,rec,fee,n;split;[exact At|split;[exact First|split;[exact Order|split;[exact Fee|split;[now exists head|]]]]].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At First))as Mf.
intros h H;rewrite(unique_system_driver first h head (proj1 Mf) H Head);exact(conj Root(conj Paid(conj Pot(conj Max Fund)))).
Qed.
End Qz1222.

Module Qz1223.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import Qz1d Qz82 Qz81 Qze8 Qz6de Qz451 Qz94a Qz8cd Qz831 Qze9 Qz93a.
Open Scope N_scope.
Import Qz2f0.
Import Qz984.
Import Qz3 Qz5 Qz986 Qz17 Qz81a Qz860 Qz823 Qz22 Qz437 Qz865 Qz869 Qz62f Qz5f Qz1c6 Qz91d Qz886 Qz8a1 Qz8bf Qz870 Qz8ab Qz8b5 Qz82a.


Import Qz1100.
Import Qz1222 Qz7e Qz60f Qz5f2 Qz84d Qz463 Qz1a3 Qz2a3.
Definition first_system_head {F}(start:state 64 F) lower(h:state 64 F):=exists sys last ret,
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys /\
(forall other,reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)other ->clock other<=clock sys) /\
evaluate(function_body guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),last) /\lower<=clock last /\
reached(function_body guestFn_process_unchecked_system_transaction)sys driver h.
End Qz1223.

Module Qz1224.
Import Base.
Import string.
Import mlstring.
Import Qzce Qz6e4 Qz6e8 Qz6f6 Qz6e1 Qz240 Qz82b Qz27a Qz860 Qz823 Qz861 Qz701 Qz81a.
Open Scope N_scope.

Definition grant_driver_price credit := 9+(4+ordered_row)*credit.
Definition grant_block_work message transaction :=
block_work_total(window_block_sites running_set_price unit_root_price transaction
(remaining_prices message incorporation_work counted_access_price running_state_root)).
Definition quote_grant_block credit :=
match normal_lookup(message_table_at(grant_driver_price credit))(strlit "process_message_call") with
| None => None
| Some message =>
match transaction_cost message incorporation_work with
| None => None
| Some transaction => Some(grant_block_work message transaction)
end
end.
Definition quote_grant_score credit :=
option_map (capped_header_block_score running_set_price unit_root_price) (quote_grant_block credit).
(* For a singleton root the reflected potential adds at most two to the initial grant. *)
Definition regular_root_credit:N:=N.max 16777216 30000000+2.
End Qz1224.

Module Qz1225.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Qz100a Qz2b7 Qz93 Qz17e Qz1d Qz19d Qz7e Qz5 Qz3 Qz17 Qz7 Qz8c Qz1a2 Qz4b Qz9b4.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem returning_copy_keeps_older_words {F}(s t:state 64 F) de se ne dst n:
mapped s ->eval s de=Some(ValWord dst) ->eval s ne=Some(ValWord n) ->
w2n dst+w2n n<=w2n heap_limit ->
evaluate(discard "memcpy"[de;se;ne],s)=(None,t) ->
globals t=globals s /\
forall a,w2n a+8<=w2n dst ->memory t a=memory s a.
Proof.
intros Map Destination Length Room Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)
as(args & body & ls & sh & ret & last & Args & Lookup & Copy & _ & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Enter:entry_call s(strlit "memcpy")[de;se;ne]body ls sh).
{ exists args;split;[exact Args|split;[exact Lookup|]].
exact(returned_discard_has_clock _ _ _ _ Run). }
pose proof Lookup as CodeLookup;rewrite(proj1 Map)in CodeLookup.
assert(Frame:globals last=globals s).
{ exact(copy_globals_env (strlit "memcpy") eq_refl args body ls sh CodeLookup en last _ (proj1 Map) Copy). }
split;[exact Frame|].
intros a Older.
assert(Avoid:memcpy_avoids s [de;se;ne]a).
{ intros d source len A;cbn[OPT_MMAP]in A;rewrite Destination,Length in A.
destruct(eval s se)as[v|]in A;[injection A as <- _ <-|discriminate A].
assert(w2n heap_limit+32<dimword 64)by(vm_compute;reflexivity).
split;[lia|split;[lia|now left]]. }
pose proof(memcpy_summary s _ body ls sh a (proj1 Map) Enter Avoid)as SeparatedRanges.
assert(Check:table_routine 1(strlit "memcpy")=true)by(vm_compute;reflexivity).
exact(table_routine_sound body en a 1 (proj1 Map) SeparatedRanges _ _ _ _ _ Check CodeLookup
en last _ (reached_root _ _) Copy).
Qed.
End Qz1225.

Module Qz1226.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1225 Qz2f9 Qz2a0 Qz50 Qz191 Qz7e Qz19d Qz5 Qz3 Qz1 Qz17 Qz7 Qz162 Qz4b Qz63.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import alignment.
Import Ast.
Import Qz580 Qz15c Qz15f Qz46 Qz31f.
Definition copied_words {F}(s t:state 64 F)(src dst:word 64) count:Prop:=
forall i,i<count ->memory t(dst+n2w(8*i))%w=memory s(src+n2w(8*i))%w.
Theorem returning_word_copy_allocation {F}(s t:state 64 F) key de se tail hp src count ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->aligned 3 src ->
w2n src+8*count<=w2n hp ->8*count+32<dimword 64 ->eval s de=Some(ValWord(n2w(8*count))) ->
(forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))de=eval s de) ->
(forall(z:state 64 F),memory z=memory s ->memaddrs z=memaddrs s ->be z=be s ->
eval(set_var key(ValWord hp)(set_locals(locals s)z))se=Some(ValWord src)) ->
evaluate(DecCall key One(strlit "alloc")[de](Seq(discard "memcpy"[Var Local key;se;de])tail),s)=(Some(panSem.Return ret),t) ->
let next:=heap_next hp(n2w(8*count))in
exists u last,mapped u /\heap_ptr_at u next /\w2n hp+8*count<=w2n next<=w2n heap_limit /\
globals u=(globals s |+ (strlit "heap_ptr",ValWord next)) /\locals u=(locals s |+ (key,ValWord hp)) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\copied_words s u src hp count /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros Map Heap Limit Al As Before Cap Len Size Source Run next.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & sh & value & allocated & done_ & Args & Lookup & Alloc & After & ->).
rewrite(proj1 Map)in Lookup.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup)
as(n & -> & Nloc & ->).
assert(Nval:eval s de=Some(ValWord n)).
{ cbn[OPT_MMAP]in Args;destruct(eval s de)as[z|]eqn:E in Args;[|discriminate Args].
injection Args as <-;exact E. }
destruct(heap_alloc_return (set_locals ls(dec_clock s)) allocated n value (proj1 Map) Nloc Alloc)
as(p & Old & Space & Top & -> & Memory & Globals).
change(heap_ptr_at s p)in Old;unfold heap_ptr_at in Old,Heap;rewrite Heap in Old;injection Old as <-.
specialize(Space Limit).
set(before:=set_var key(ValWord hp)(set_locals(locals s)allocated))in *.
destruct(returning_sequence (discard "memcpy"[Var Local key;se;de]) tail before done_ ret
eq_refl After)as(u & Copy & TailRun).
assert(Mb:mapped before)by exact(mapped_preserved _ _ _ _ Alloc Map).
assert(Destination:eval before(Var Local key)=Some(ValWord hp)).
{ unfold before;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key=key));[reflexivity|contradiction]. }
assert(Length:eval before de=Some(ValWord n))by(unfold before;now rewrite Size,Nval).
destruct(returning_copy_keeps_older_words before u _ _ _ hp n Mb Destination Length ltac:(lia) Copy)
as(Frame & Writes).
assert(Gu:globals u=(globals s |+ (strlit "heap_ptr",ValWord(heap_next hp n))))by exact(eq_trans Frame Globals).
rewrite Len in Nval;injection Nval as <-.
assert(Sz:w2n(@n2w 64 (8*count))=8*count)by(rewrite w2n_n2w;apply N.mod_small;lia). change(w2n hp+w2n(@n2w 64(8*count))<=w2n next)in Space;rewrite Sz in Space.
change(w2n next<=w2n heap_limit)in Top.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Domain & _ & Endian & _).
assert(Src:eval before se=Some(ValWord src))by(exact(Source allocated Memory Domain Endian)).
pose proof(order_slots_copy_call before u (Var Local key) se de src hp count (proj1 Mb) Destination Src Length Cap As Al Before
ltac:(pose proof(w2n_lt next);lia) Copy)as Image.
exists u,done_;split;[exact(mapped_preserved _ _ _ _ Copy Mb)|split].
- unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- split;[lia|split;[exact Gu|split;[rewrite(discard_call_locals _ _ _ _ Copy);reflexivity|split]]].
+ intros a OldCell;rewrite Writes by exact OldCell;exact(f_equal(fun m=>m a)Memory).
+ split;[|exact(conj TailRun eq_refl)].
intros i I;specialize(Image(n2w i));rewrite w2n_n2w,N.mod_small in Image by lia;specialize(Image I).
rewrite !order_slot_offset,!w2n_n2w,!N.mod_small in Image by lia.
rewrite Image;exact(f_equal(fun m=>m(src+n2w(8*i))%w)Memory).
Qed.
End Qz1226.

Module Qz1227.
Import Base.
Import words.
Import panSem.
Import Qz9fd Qzdb Qz162 Qzefd Qz67b Qz9f7 Qz39b Qzd6c Qz46 Qz4b.
Import Ast.
Import mlstring.
Import string.
Import Qz5 Qz3 Qz6b5 Qz162 Qzd6c Qz1 Qz17 Qz1d.
Open Scope N_scope.
Definition separated_row_word (hp:word 64) r (word_address:word 64):=
let a:=table_arrays_at r in
exists base bytes,88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n hp /\
table_outside_segment base bytes (table_address r)(array_keys a)(array_nodes a)(array_order a)
(array_capacity a)(Qz9fd.table_stride r) /\contained_word base bytes word_address.
Lemma separated_row_set_word {F}(en z:state 64 F)hp r key value ret w:
reusable_instance_ready en hp r ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->mapped en ->
has_word en(strlit "t")(table_address r) ->has_word en(strlit "key")key ->has_word en(strlit "value")value ->
evaluate(function_body guestFn_htab_set,en)=(Some(panSem.Return ret),z) ->
separated_row_word hp r w ->memory z w=memory en w.
Proof.
intros Ready H Limit E T K V Run (base & bytes & Low & Size & Top & Apart & Own).
exact(reusable_set_segment en z hp r key value ret Ready H Limit E T K V Run base bytes w Low Size Top Apart Own).
Qed.
Lemma owned_row_slot hp r owns base bytes off:
apart_from owns r ->owns base bytes ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(hp:word 64) ->
off+8<=bytes ->separated_row_word hp r (base+n2w off)%w.
Proof.
intros Apart O Low Size Top Slot;exists base,bytes;split;[exact Low|split;[exact Size|split;[exact Top|split]]].
- exact(proj1(apart_as_segments owns r)Apart _ _ O).
- pose proof(w2n_lt hp);unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz1227.

Module Qz1228.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Qze53 Qze20 Qze1d Qzd78 Qz1227 Qz67b Qz9f7 Qzd6c Qz9fd Qz40a Qz657.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma cache_heap_advance {F}(s:state 64 F)hp next row:
truncate_row s hp row ->w2n hp<=w2n next ->truncate_row s next row.
Proof.
intros((B & Width & Wide & Contents) & Links) Grow;split;[split;[exact B|split;[exact Width|split;[exact Wide|]]]|exact Links].
exact(reusable_contents_frame s s hp next _ _ _ (table_lanes row)_ Contents Grow Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma moved_cache_separation {F}(t:state 64 F)hp stop row nodes ord w:
reusable_instance_ready t stop(relocated_row row hp nodes ord) ->w2n hp<=w2n stop ->
separated_row_word hp row w ->separated_row_word stop(relocated_row row hp nodes ord)w.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & ((_ & NR & _) & _ & KN & _) & _)
Grow (base & bytes & Low & Sz & Top & (Header & _) & Own).
exists base,bytes;split;[exact Low|split;[exact Sz|split;[lia|split;[|exact Own]]]].
unfold table_outside_segment;split;[exact Header|].
cbn[relocated_row table_arrays_at array_keys array_nodes array_order]in KN,NR|-*;unfold segment_apart;repeat split;left;lia.
Qed.
End Qz1228.

Module Qz1229.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition cache_copy_arrays:=match function_body guestFn_htab_copy with
|Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (Seq _ q)))=>q|_=>Skip end.

Theorem returned_cache_header {F}(s t:state 64 F) tab hp cap stride ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->aligned 3 tab ->w2n tab+88<=w2n hp ->
has_word s(strlit "t")tab ->leaf_table_slot s tab 80 (n2w cap) ->leaf_table_slot s tab 8 (n2w stride) ->
evaluate(function_body guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
let next:=heap_next hp(n2w 88)in
exists u last,mapped u /\heap_ptr_at u next /\w2n hp+88<=w2n next<=w2n heap_limit /\
has_word u(strlit "t")tab /\has_word u(strlit "n")hp /\
has_word u(strlit "nodecap")(n2w cap) /\has_word u(strlit "stride")(n2w stride) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\copied_words s u tab hp 11 /\
evaluate(cache_copy_arrays,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M H Lim Al At Older T [Dc C] [Ds S] Run next.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & Read & Rest & ->).
change (eval s (Qz153.table_arg 80)=Some v) in Read.
rewrite(header_read_at s tab 80 _ T Dc C)in Read;injection Read as <-.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v & prior & Read & Body & ->).
set(pre:=set_var(strlit "nodecap")(ValWord(n2w cap))s)in *.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
change (eval pre (Qz153.table_arg 8)=Some v) in Read.
rewrite(header_read_at pre tab 8 _ Tp Ds S)in Read;injection Read as <-.
set(en:=set_var(strlit "stride")(ValWord(n2w stride))pre)in *.
assert(Te:has_word en(strlit "t")tab)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tp).
destruct(returning_word_copy_allocation en prior (strlit "n")(Const(n2w 88))(Var Local(strlit "t"))
cache_copy_arrays hp tab 11 ret M H Lim Al At Older ltac:(vm_compute;reflexivity) eq_refl
ltac:(intros;reflexivity)
ltac:(intros;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Te) Body)
as(u & last & Mu & Hu & Fit & Gu & Lu & Old & Image & Tail & End).
exists u,last;split;[exact Mu|split;[exact Hu|split;[exact Fit|]]].
assert(Local:has_word u(strlit "t")tab /\has_word u(strlit "n")hp /\
has_word u(strlit "nodecap")(n2w cap) /\has_word u(strlit "stride")(n2w stride)).
{ unfold has_word;rewrite Lu;unfold en,pre;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Local as(Tu & Nu & Cu & Su);exact(conj Tu(conj Nu(conj Cu(conj Su(conj Old(conj Image(conj Tail End))))))).
Qed.
End Qz1229.

Module Qz122a.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Qz7 Qz153 Qz7f Qz4c Qz4d Qz46.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition copy_component key off size tail:prog 64:=
DecCall key One(strlit "alloc")[size]
(Seq(discard "memcpy"[Var Local key;table_arg off;size])
(Seq(Store(increment(strlit "n")(n2w off))(Var Local key))tail)).

Theorem returned_copy_component {F}(s t:state 64 F) key off size tail hp tab hdr src count ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->aligned 3 hp ->aligned 3 src ->
w2n src+8*count<=w2n hp ->8*count+32<dimword 64 ->w2n hdr+off+8<=w2n hp ->
key<>strlit "t" ->key<>strlit "n" ->has_word s(strlit "t")tab ->has_word s(strlit "n")hdr ->
leaf_table_slot s tab off src ->eval s size=Some(ValWord(n2w(8*count))) ->
(forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))size=eval s size) ->
evaluate(copy_component key off size tail,s)=(Some(panSem.Return ret),t) ->
let next:=heap_next hp(n2w(8*count))in
exists u last,mapped u /\heap_ptr_at u next /\w2n hp+8*count<=w2n next<=w2n heap_limit /\
locals u=(locals s |+ (key,ValWord hp)) /\memaddrs u=memaddrs s /\
leaf_table_slot u hdr off hp /\
(forall a,w2n a+8<=w2n hp ->a<>(hdr+n2w off)%w ->memory u a=memory s a) /\
copied_words s u src hp count /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M H L Al As Older Size Fit K J T N [Dom Cell] Len Same Run next.
assert(Read:forall(z:state 64 F),memory z=memory s ->memaddrs z=memaddrs s ->be z=be s ->
eval(set_var key(ValWord hp)(set_locals(locals s)z))(table_arg off)=Some(ValWord src)).
{ intros z Mem D B;apply(header_read_at _ tab).
- unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption.
- change(memaddrs z (tab+n2w off)%w);rewrite D;exact Dom.
- change(memory z (tab+n2w off)%w=Word src);rewrite Mem;exact Cell. }
destruct(returning_word_copy_allocation s t key size (table_arg off) _ hp src count ret M H L Al As Older Size Len Same Read Run)
as(x & last & Mx & Hx & Ext & Gx & Lx & Old & Image & Body & End).
destruct(returning_sequence (Store(increment(strlit "n")(n2w off))(Var Local key)) tail x last ret eq_refl Body)
as(u & StoreRun & Rest).
assert(Nx:has_word x(strlit "n")hdr).
{ unfold has_word;rewrite Lx,FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption. }
assert(Kx:has_word x key hp).
{ unfold has_word;rewrite Lx,FLOOKUP_UPDATE;destruct(decide _);try congruence;assumption. }
destruct(stored_word x u _ (Var Local key) _ hp (increment_eval _ _ _ _ Nx) Kx StoreRun)as(D & W & Frame).
destruct(store_keeps_bindings _ _ _ _ StoreRun)as(Lu & Gu).
assert(Du:memaddrs u=memaddrs s).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt.
pose proof(proj1(evaluate_invariants _ _ _ _ Rest))as De.
change(memaddrs(state_frame t)=memaddrs s)in Dt;rewrite End in Dt;change(memaddrs last=memaddrs s)in Dt;congruence. }
exists u,last;split;[exact(mapped_preserved _ _ _ _ StoreRun Mx)|split;[unfold heap_ptr_at;rewrite Gu;exact Hx|]].
split;[exact Ext|split;[congruence|split;[exact Du|split]]].
- split;[rewrite(proj1(evaluate_invariants _ _ _ _ StoreRun));exact D|exact W].
- split;[intros;rewrite Frame by assumption;auto|split;[|exact(conj Rest End)]].
intros i I;rewrite Frame;[apply Image;exact I|intro Eq;apply(f_equal w2n)in Eq;
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt next);fold next in Ext;lia);lia].
Qed.
End Qz122a.

Module Qz122b.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import extra.
Import Qz1229 Qz122a Qz17f Qz170 Qz4d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Inductive component := key_array | node_array | order_array.
Definition component_name c:=strlit(match c with key_array=>"keys"|node_array=>"nodes"|order_array=>"order" end).
Definition component_offset c:N:=match c with key_array=>32|node_array=>40|order_array=>48 end.
Definition component_lanes lanes c:N:=match c with key_array=>lanes|node_array=>4|order_array=>1 end.
Definition component_width c:exp 64:=match c with key_array=>Var Local(strlit "stride")|node_array=>Const(n2w 32)|order_array=>Const(n2w 8) end.
Definition component_count cap lanes c:=(cap+1)*component_lanes lanes c.
Fixpoint copy_schedule cs:prog 64:=match cs with []=>panLang.Return(Var Local(strlit "n"))
|c::rest=>copy_component(component_name c)(component_offset c)(grow_amount(strlit "nodecap")(component_width c))(copy_schedule rest) end.
Lemma cache_array_schedule:cache_copy_arrays=copy_schedule[key_array;node_array;order_array].
Proof. reflexivity. Qed.
Definition copy_bindings {F}(s:state 64 F) tab hdr cap lanes:=
has_word s(strlit "t")tab /\has_word s(strlit "n")hdr /\has_word s(strlit "nodecap")(n2w cap) /\has_word s(strlit "stride")(n2w(8*lanes)).
Definition component_before {F}(s:state 64 F)(tab hp:word 64) cap lanes c src:=
leaf_table_slot s tab(component_offset c)src /\aligned 3 src /\w2n src+8*component_count cap lanes c<=w2n hp.
Definition component_effect {F}(s u:state 64 F)hdr hp cap lanes c src:=
let off:=component_offset c in let count:=component_count cap lanes c in
leaf_table_slot u hdr off hp /\copied_words s u src hp count /\
(forall a,w2n a+8<=w2n hp ->a<>(hdr+n2w off)%w ->memory u a=memory s a).
Theorem schedule_step {F}(s t:state 64 F) tab hdr hp cap lanes c cs src ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n hdr+88<=w2n hp ->
copy_bindings s tab hdr cap lanes ->component_before s tab hp cap lanes c src ->
evaluate(copy_schedule(c::cs),s)=(Some(panSem.Return ret),t) ->
let count:=component_count cap lanes c in let next:=heap_next hp(n2w(8*count))in
exists u last,mapped u /\heap_ptr_at u next /\aligned 3 next /\w2n hp+8*count<=w2n next<=w2n heap_limit /\
copy_bindings u tab hdr cap lanes /\memaddrs u=memaddrs s /\component_effect s u hdr hp cap lanes c src /\
evaluate(copy_schedule cs,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros M H Al L Floor (T & Nn & C & S) (Slot & Asrc & Ext) Run count next.
assert(W:eval s(component_width c)=Some(ValWord(n2w(8*component_lanes lanes c))))by(destruct c;[exact S|reflexivity|reflexivity]).
pose proof(growth_amount_named s _ _ _ _ C W)as Length.
replace ((cap+1)*(8*component_lanes lanes c))with(8*count)in Length by(unfold count,component_count;nia).
assert(Max:8*count+32<dimword 64).
{ change(w2n heap_limit)with 2952790016 in L;change(dimword 64)with 18446744073709551616;fold count in Ext;lia. }
destruct(returned_copy_component s t (component_name c)(component_offset c) _ (copy_schedule cs) hp tab hdr src count ret
M H L Al Asrc Ext Max ltac:(destruct c;cbn[component_offset];lia)
ltac:(destruct c;discriminate) ltac:(destruct c;discriminate) T Nn Slot Length
ltac:(intros;destruct c;cbn[grow_amount component_name component_width eval OPT_MMAP set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity) Run)
as(u & last & Mu & Hu & Fit & Lu & D & Slot' & Keep & Image & Tail & End).
exists u,last;split;[exact Mu|split;[exact Hu|split;[apply aligned_align|split;[exact Fit|]]]].
assert(B:copy_bindings u tab hdr cap lanes).
{ unfold copy_bindings,has_word;rewrite Lu;destruct c;cbn[component_name];rewrite !FLOOKUP_UPDATE;auto. }
exact(conj B(conj D(conj (conj Slot'(conj Image Keep))(conj Tail End)))).
Qed.
End Qz122b.

Module Qz122c.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Qz122b Qz4d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Fixpoint array_images {F}(s t:state 64 F)hdr hp cap lanes src cs:Prop:=
match cs with []=>heap_ptr_at t hp |c::rest=>
let count:=component_count cap lanes c in let next:=heap_next hp(n2w(8*count))in
w2n hp+8*count<=w2n next<=w2n heap_limit /\leaf_table_slot t hdr(component_offset c)hp /\
copied_words s t(src c)hp count /\array_images s t hdr next cap lanes src rest end.
Definition outside_updates hdr cs a:=forall c,List.In c cs ->a<>(hdr+n2w(component_offset c):word 64)%w.
Lemma offset_small c:component_offset c+8<=88.
Proof. destruct c;vm_compute;discriminate || reflexivity. Qed.
Lemma offset_distinct c d:component_offset c=component_offset d ->c=d.
Proof. destruct c,d;congruence || discriminate. Qed.
Lemma array_images_transport {F}(s u last t:state 64 F)hdr hp cap lanes src cs:
state_frame t=state_frame last ->
(forall c,List.In c cs ->copied_words s u(src c)(src c)(component_count cap lanes c)) ->
array_images u last hdr hp cap lanes src cs ->array_images s t hdr hp cap lanes src cs.
Proof.

intros Frame;revert hp;induction cs as[|c cs IH];intros hp Src Images;cbn in Images|-*.
- unfold heap_ptr_at;change(FLOOKUP(globals(state_frame t))(strlit "heap_ptr")=Some(ValWord hp));rewrite Frame;exact Images.
- destruct Images as(Fit & Slot & Image & Tail);split;[exact Fit|split].
+ change(leaf_table_slot(state_frame t) hdr (component_offset c) hp);rewrite Frame;exact Slot.
+ split;[intros i I;rewrite (f_equal (fun z=>memory z(hp+n2w(8*i))%w)Frame : memory t(hp+n2w(8*i))%w=memory last(hp+n2w(8*i))%w),Image by exact I;apply(Src c(or_introl eq_refl));exact I|].
apply IH;[intros d D;apply Src;right;exact D|exact Tail].
Qed.
Theorem copy_schedule_images {F}(s t:state 64 F)tab hdr hp cap lanes src cs ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n hdr+88<=w2n hp ->
w2n tab+88<=w2n hdr ->copy_bindings s tab hdr cap lanes ->List.NoDup cs ->
(forall c,List.In c cs ->component_before s tab hdr cap lanes c(src c)) ->
evaluate(copy_schedule cs,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hdr /\array_images s t hdr hp cap lanes src cs /\
forall a,w2n a+8<=w2n hp ->outside_updates hdr cs a ->memory t a=memory s a.
Proof.
revert s t hp;induction cs as[|c cs IH];intros s t hp M H Al L Floor Tab B Dist Sources Run.
- destruct B as(_ & Nn & _);cbn[copy_schedule]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Nn in Run.
destruct(_<=?_)in Run;[|discriminate Run];injection Run as <- <-;split;[reflexivity|split;[exact H|reflexivity]].
- inversion Dist as[|? ? Fresh NoDup];subst.
pose proof(Sources c(or_introl eq_refl))as(Slot & Asrc & Ext).
destruct(schedule_step s t tab hdr hp cap lanes c cs (src c)ret M H Al L Floor B
(conj Slot(conj Asrc (N.le_trans _ (w2n hdr) (w2n hp) Ext ltac:(lia)))) Run)
as(u & last & Mu & Hu & Au & Fit & Bu & Du & (New & Image & Keep) & Tail & Frame).
set(count:=component_count cap lanes c)in *;set(next:=heap_next hp(n2w(8*count)))in *.
assert(Small:=offset_small c).
assert(Below:forall a,w2n a+8<=w2n hdr ->memory u a=memory s a).
{ intros a A;apply Keep;[lia|intro Eq;rewrite Eq,frame_slot_offset in A by(pose proof(w2n_lt hp);lia);lia]. }
assert(Src:forall d,List.In d cs ->component_before u tab hdr cap lanes d(src d)).
{ intros d D;destruct(Sources d(or_intror D))as([Dom Cell] & Align & Bound).
split;[split;[rewrite Du;exact Dom|unfold gas_cell;rewrite Below;[exact Cell|pose proof(offset_small d);
rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia]]|auto]. }
destruct(IH u last next Mu Hu Au (proj2 Fit) ltac:(lia) Tab Bu NoDup Src Tail)as(R & Images & Old).
assert(Final:forall a,memory t a=memory last a).
{ intros a;change(memory(state_frame t)a=memory(state_frame last)a);now rewrite Frame. }
split;[exact R|split].
+ cbn[array_images];fold count next;split;[exact Fit|split].
* destruct New as(D & Written);split.
-- rewrite(proj1(evaluate_invariants _ _ _ _ Run)),<-Du;exact D.
-- unfold gas_cell;rewrite Final,Old;[exact Written|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia|].
intros d In Eq;apply(f_equal w2n)in Eq;pose proof(offset_small d).
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia).
apply Fresh;replace c with d by(apply offset_distinct;lia);exact In.
* split.
-- intros i I;rewrite Final,Old;[apply Image;exact I|rewrite frame_slot_offset by(pose proof(w2n_lt next);lia);lia|].
intros d In Eq;apply(f_equal w2n)in Eq;pose proof(offset_small d).
rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt next);lia);lia.
-- eapply array_images_transport;[exact Frame| |exact Images].
intros d In i I;apply Below;destruct(Sources d(or_intror In))as(_ & _ & Bound).
rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia.
+ intros a A Apart;rewrite Final,Old;[apply Keep;[exact A|apply Apart;left;reflexivity]|lia|].
intros d In;apply Apart;right;exact In.
Qed.
End Qz122c.

Module Qz122d.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Qz1229 Qz122b Qz122c Qz4d Qz46 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition cache_components:=[key_array;node_array;order_array].
Theorem returned_cache_images {F}(s t:state 64 F)tab hp cap lanes src ret:
mapped s ->heap_ptr_at s hp ->aligned 3 hp ->aligned 3 tab ->w2n hp<=w2n heap_limit ->w2n tab+88<=w2n hp ->
has_word s(strlit "t")tab ->leaf_table_slot s tab 80(n2w cap) ->leaf_table_slot s tab 8(n2w(8*lanes)) ->
(forall c,component_before s tab hp cap lanes c(src c)) ->
evaluate(function_body guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\array_images s t hp (heap_next hp(n2w 88)) cap lanes src cache_components /\
(forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->memory t(hp+n2w(8*i))%w=memory s(tab+n2w(8*i))%w) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M H Al At L Tab T Cap Str Src Run.
destruct(returned_cache_header s t tab hp cap (8*lanes) ret M H L Al At Tab T Cap Str Run)
as(u & last & Mu & Hu & Fit & Tu & Nu & Cu & Su & Old & Image & Tail & Frame).
set(next:=heap_next hp(n2w 88))in *.
assert(Du:memaddrs u=memaddrs s).
{ pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dt;pose proof(proj1(evaluate_invariants _ _ _ _ Tail))as Dl.
change(memaddrs(state_frame t)=memaddrs s)in Dt;rewrite Frame in Dt;change(memaddrs last=memaddrs s)in Dt;congruence. }
assert(Sources:forall c,List.In c cache_components ->component_before u tab hp cap lanes c(src c)).
{ intros c _;destruct(Src c)as([D Cell] & Align & Ext);split;[split;[rewrite Du;exact D|unfold gas_cell;rewrite Old;[exact Cell|pose proof(offset_small c);
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]|auto]. }
rewrite cache_array_schedule in Tail.
assert(Dist:List.NoDup cache_components)by(repeat constructor;cbn;intuition discriminate).
destruct(copy_schedule_images u last tab hp next cap lanes src cache_components ret Mu Hu ltac:(apply aligned_align)
(proj2 Fit)(proj1 Fit) Tab (conj Tu(conj Nu(conj Cu Su))) Dist Sources Tail)as(R & Arrays & Same).
assert(Final:forall a,memory t a=memory last a).
{ intros a;change(memory(state_frame t)a=memory(state_frame last)a);now rewrite Frame. }
split;[exact R|split].
- eapply array_images_transport;[exact Frame| |exact Arrays].
intros c In i I;apply Old;destruct(Src c)as(_ & _ & Ext);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split.
+ intros i I I4 I5 I6;rewrite Final,Same;[apply Image;exact I|rewrite frame_slot_offset by(pose proof(w2n_lt next);lia);lia|].
intros c In Eq;apply(f_equal w2n)in Eq;pose proof(offset_small c);rewrite !frame_slot_offset in Eq by(pose proof(w2n_lt next);lia).
destruct c;cbn[component_offset]in Eq;lia.
+ intros a A;rewrite Final,Same;[apply Old;exact A|lia|];intros c In Eq;subst a;pose proof(offset_small c);
rewrite frame_slot_offset in A by(pose proof(w2n_lt next);lia);lia.
Qed.
End Qz122d.

Module Qz122e.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Qz122d Qz122c Qz122b Qz9fa Qz9f7 Qzd6c Qz9fd Qz17c Qz186 Qz559.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition row_component row c:=let a:=table_arrays_at row in match c with
|key_array=>array_keys a|node_array=>array_nodes a|order_array=>array_order a end.

Theorem reusable_copy_inputs {F}(s:state 64 F)hp row:
mapped s ->reusable_instance_ready s hp row ->
let tab:=table_address row in let lanes:=table_lanes row in let cap:=array_capacity(table_arrays_at row)in
aligned 3 tab /\w2n tab+88<=w2n hp /\leaf_table_slot s tab 80(n2w cap) /\leaf_table_slot s tab 8(n2w(8*lanes)) /\
forall c,component_before s tab hp cap lanes c(row_component row c).
Proof.
intros M (_ & Width & Wide & Half & Ak & An & Ao & End & pos & next & live & slots & Layout & Header & _) tab lanes cap.
fold cap in End,Layout,Header;unfold insertion_table_layout in Layout.
destruct Layout as((Tn & No & Eo) & Tk & Kn & Pos & Sz & [D _] & S & K & Nn & P & O).
assert(At:aligned 3 tab).
{ apply mapped_word_aligned;rewrite <-(proj2 M);change(memaddrs s(tab+n2w 0)%w)in D;rewrite(proj1 WORD_ADD_0)in D;exact D. }
split;[exact At|split;[unfold tab;lia|split;[apply Header;right;right;left;reflexivity|split;[exact S|]]]].
intros c;destruct c;unfold component_before;cbn[row_component component_offset component_count component_lanes];
split;[exact K|split;[exact Ak|]|exact Nn|split;[exact An|]|exact O|split;[exact Ao|]];
unfold table_stride in Kn;unfold lanes,component_count;cbn[component_lanes];nia.
Qed.
Theorem reusable_copy_images {F}(s t:state 64 F)hp row ret:
mapped s ->reusable_instance_ready s hp row ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "t")(table_address row) ->evaluate(function_body guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
let cap:=array_capacity(table_arrays_at row)in let lanes:=table_lanes row in
ret=ValWord hp /\array_images s t hp(heap_next hp(n2w 88))cap lanes(row_component row)cache_components /\
(forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->memory t(hp+n2w(8*i))%w=memory s(table_address row+n2w(8*i))%w) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Ready H Al L T Run cap lanes.
destruct(reusable_copy_inputs s hp row M Ready)as(At & Low & Cap & Str & Src).
exact(returned_cache_images s t (table_address row)hp cap lanes(row_component row)ret M H Al At L Low T Cap Str Src Run).
Qed.
End Qz122e.

Module Qz122f.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import SourceSemantics Parameters.
Import Qz598 Qz579 Qz580 Qz642 Qz54c Qz553 Qz595 Qz328 Qz46 Qz4d Qz15c Qz159 Qz157 Qz560 Qz594.
Open Scope N_scope.
Lemma image_order_slots {F}(s t:state 64 F) old new cap:
copied_words s t old new(cap+1) ->forall i,w2n i<=cap ->memory t(order_slot new i)=memory s(order_slot old i).
Proof. intros Copy i Ix;rewrite !order_slot_offset;apply Copy;lia. Qed.
Lemma image_node_cells {F}(s t:state 64 F) old new cap:
mapped t ->sourceBase<=w2n new ->w2n new+(cap+1)*32<=scratchStart ->aligned 3 new ->
copied_words s t old new((cap+1)*4) ->forall i off,w2n i<=cap ->List.In off [0;8;16;24] ->
memory t(node_field_word new i(n2w off))=memory s(node_field_word old i(n2w off)) /\memaddrs t(node_field_word new i(n2w off)).
Proof.
intros M B E Al Copy i off Ix In;assert(Lane:exists j,off=8*j /\j<4).
{ destruct In as[<-|[<-|[<-|[<-|[]]]]];[exists 0|exists 1|exists 2|exists 3];split;reflexivity. }
destruct Lane as(j & -> & J);rewrite !array_field_address;split;[apply Copy;lia|].
rewrite(proj2 M);apply heap_word_access;assert(Small:scratchStart<dimword 64)by reflexivity;
try(rewrite frame_slot_offset by lia;lia);apply aligned_offset;[exact Al|lia|lia].
Qed.
Theorem image_key_bits {F}(s t:state 64 F) old new cap lanes size:
mapped s ->mapped t ->be t=be s ->aligned 3 old ->aligned 3 new ->
sourceBase<=w2n old ->w2n old+(cap+1)*(8*lanes)<=scratchStart ->
sourceBase<=w2n new ->w2n new+(cap+1)*(8*lanes)<=scratchStart ->size<=8*lanes ->
copied_words s t old new((cap+1)*lanes) ->forall i q,w2n i<=cap ->w2n q<size*8 ->
key_bit t(slot_address new i(8*lanes))q=key_bit s(slot_address old i(8*lanes))q.
Proof.
intros M Mt End Ao An Bo Eo Bn En Width Copy i q Ix Cut.
assert(Cells:forall idx,w2n idx<(cap+1)*lanes ->memory t(order_slot new idx)=memory s(order_slot old idx)).
{ intros;rewrite !order_slot_offset;apply Copy;assumption. }
pose proof(relocated_word_bytes s t old new ((cap+1)*lanes) M Mt End Ao An Bo ltac:(nia) Bn ltac:(nia) Cells)as Bytes.
set(j:=w2n q/8);assert(J:j<size)by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
pose proof(N.mul_le_mono_r _ _ (8*lanes) Ix)as Off.
unfold key_bit;fold j;unfold slot_address.
change(byte_offset new(w2n i*(8*lanes))+n2w j)%w with(byte_offset(byte_offset new(w2n i*(8*lanes)))j).
change(byte_offset old(w2n i*(8*lanes))+n2w j)%w with(byte_offset(byte_offset old(w2n i*(8*lanes)))j).
rewrite !offset_add,Bytes by nia;reflexivity.
Qed.
End Qz122f.

Module Qz1230.
Import Base Classical.
Import words.
Import panSem.
Import Qzd9f Qz15a Qzd80 Qz849 Qz83a Qz157 Qzd98.
Open Scope N_scope.

Theorem copied_journal_parents {F} (s:state 64 F) (m:repair_memory) nodes moved root bits live tag :
journal_parent_links (memory s) nodes root bits live tag ->
ordered_nodes s nodes bits live tag ->live root ->
(forall i off,live i ->List.In off [0;8;16;24] -> m(node_field_word moved i(n2w off))=memory s(node_field_word nodes i(n2w off))) ->
journal_parent_links m moved root bits live tag.
Proof.
intros [NZ Top Back Dist Parent] Ord Root Same.
assert(Field:forall i off,live i ->List.In off [0;8;16;24] ->lookup_word m moved i off=lookup_word(memory s)nodes i off).
{ intros i off L Fit;unfold lookup_word;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root ltac:(cbn;auto));exact Top.
- intros i off L Int Lane;assert(Fit:List.In off [0;8;16;24]) by(destruct Lane;subst;cbn;auto).
rewrite(Field i off L Fit).
destruct(Ord i L) as(_ & _ & Edges);destruct(Edges Int) as(l & h & A & B & LL & HH & _).
assert(Child:live(lookup_word(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(read_valid_lookup_field _ _ _ _ _ A);exact LL|
rewrite(read_valid_lookup_field _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child ltac:(cbn;auto));exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L ltac:(cbn;auto)),(Field i 16 L ltac:(cbn;auto));exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L ltac:(cbn;auto)).
destruct(Parent i L D) as(P & I & Edge).
rewrite(Field _ 8 P ltac:(cbn;auto)),(Field _ 16 P ltac:(cbn;auto));auto.
Qed.

Import Qz15c Qzd9b.
Lemma copied_journal_order {F}(s t:state 64 F) nodes moved order fresh pos bits live tag:
indexed_order_entries(memory s)nodes order pos live tag bits ->
(forall j,w2n j<w2n pos ->memory t(order_slot fresh j)=memory s(order_slot order j)) ->
(forall i,live i ->memory t(node_field_word moved i(n2w 16))=memory s(node_field_word nodes i(n2w 16))) ->
indexed_order_entries(memory t)moved fresh pos live tag bits.
Proof.
intros Rows Order Node j J;destruct(Rows j J)as(i & Addr & Live & Tag & Idx).
exists i;split;[rewrite Order by exact J;exact Addr|split;[exact Live|split;[exact Tag|]]].
unfold lookup_word;rewrite Node by exact Live;exact Idx.
Qed.
End Qz1230.

Module Qz1231.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import SourceSemantics Parameters.
Import Qz122e Qz122f Qz1229 Qz122b Qz122c Qz122d Qz9fa Qz9f7 Qzd6c Qz9fd Qz17c Qz186 Qz559 Qz161 Qzdb Qz4d Qz46 Qz595 Qz328 Qz9f8 Qz53e Qz599 Qz59c Qz598 Qz15c Qz57e Qz157 Qz159 Qz535 Qz15a Qz560.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma moved_pool_links {F}(s t:state 64 F) old new slots:
pool_links s old slots ->(forall i,List.In i slots ->memory t(node_field_word new i(n2w 0))=memory s(node_field_word old i(n2w 0))) ->
pool_links t new slots.
Proof.
induction slots as[|i rest IH];intros Links Same;[exact I|].
destruct Links as(Head & Tail);split;[unfold node_link;rewrite Same by(now left);exact Head|].
apply IH;[exact Tail|intros;apply Same;now right].
Qed.
Definition copied_cache_row row hp keys nodes order:table_instance:=
{|table_address:=hp;table_bytes:=table_bytes row;table_lanes:=table_lanes row;
table_arrays_at:={|array_keys:=keys;array_nodes:=nodes;array_order:=order;array_half:=array_half(table_arrays_at row)|}|}.
Import Qze0f Qzda9 Qze15 Qz1230 Qzd9b Qzd9f.
Definition cache_row_shape {F}(strong:bool)(s:state 64 F)row pos next live slots:=
let tab:=table_address row in let a:=table_arrays_at row in let ns:=array_nodes a in let ord:=array_order a in
let size:=table_bytes row in let stride:=table_stride row in let cap:=array_capacity a in
insertion_table_layout s tab(array_keys a)ns ord pos size stride cap /\ node_header s tab(pool_head slots)next cap stride /\
free_node_pool s tab ns next live slots /\pool_balance pos next slots /\0<w2n next<=cap /\(forall i,live i ->0<w2n i<w2n next) /\
((pos=n2w 0 /\root_known_empty s tab /\forall i,~live i) \/(0<w2n pos /\exists root tag,
routed_index s tab ns ord root size pos cap live tag(fun i=>slot_address(array_keys a)i stride) /\
(if strong then journal_parent_links(memory s)ns root (n2w size*n2w 8)%w live tag /\
indexed_order_entries(memory s)ns ord pos live tag(n2w size*n2w 8)%w else True))).
Theorem relocated_cache_shape (strong:bool) {F}(s t:state 64 F)hp row ret pos next live slots:
mapped s ->reusable_instance_ready s hp row ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "t")(table_address row) ->evaluate(function_body guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
cache_row_shape strong s row pos next live slots ->
exists keys nodes ord stop,ret=ValWord hp /\heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit /\
(sourceBase<=w2n hp /\aligned 3 keys /\aligned 3 nodes /\aligned 3 ord /\w2n ord+(array_capacity(table_arrays_at row)+1)*8<=w2n stop) /\
cache_row_shape strong t (copied_cache_row row hp keys nodes ord) pos next live slots /\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros M Ready H Al L T Run (Layout & Head & Pool & Balance & Nx & Bound & Shape).
destruct(reusable_copy_images s t hp row ret M Ready H Al L T Run)as(R & Images & Header & Older).
pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Endian.
pose proof(reusable_copy_inputs s hp row M Ready)as(At0 & Low0 & Cap0 & St0 & _).
destruct Ready as(Base & Width & Wide & Min & Akeys & Anodes & Aorder & End & _).
set(tab:=table_address row)in *;set(a:=table_arrays_at row)in *;set(cap:=array_capacity a)in *;
set(lanes:=table_lanes row)in *;set(size:=table_bytes row)in *.
change(table_stride row)with(8*lanes)in *.
destruct Layout as((Tn & No & Eo) & Tk & Kn & Pc & Sz & Len & Str & K & Nn & Count & O).
set(keys:=heap_next hp(n2w 88)).
set(nodes:=heap_next keys(n2w(8*((cap+1)*lanes)))).
set(ord:=heap_next nodes(n2w(8*((cap+1)*4)))).
set(stop:=heap_next ord(n2w(8*((cap+1)*1)))).
change (w2n keys+8*((cap+1)*lanes)<=w2n nodes<=w2n heap_limit /\leaf_table_slot t hp 32 keys /\copied_words s t(array_keys a)keys((cap+1)*lanes) /\
w2n nodes+8*((cap+1)*4)<=w2n ord<=w2n heap_limit /\leaf_table_slot t hp 40 nodes /\copied_words s t(array_nodes a)nodes((cap+1)*4) /\
w2n ord+8*((cap+1)*1)<=w2n stop<=w2n heap_limit /\leaf_table_slot t hp 48 ord /\copied_words s t(array_order a)ord((cap+1)*1) /\heap_ptr_at t stop)in Images.
destruct Images as(Kfit & KP & KC & Nfit & NP & NC & Ofit & OP & OC & Stop).
rewrite N.mul_1_r in OC.
assert(Kstart:w2n hp+88<=w2n keys).
{ destruct(returned_cache_header s t tab hp cap (8*lanes)ret M H L Al At0 Low0 T Cap0 St0 Run)as(_ & _ & _ & _ & Fit & _);exact(proj1 Fit). }
assert(Ak:aligned 3 keys)by apply aligned_align;assert(An:aligned 3 nodes)by apply aligned_align;assert(Ao:aligned 3 ord)by apply aligned_align.
assert(B:sourceBase<=w2n hp)by lia.
assert(Ranges:array_ranges hp nodes ord cap)by(unfold array_ranges;lia).
assert(HeaderCell:forall i,i<11 ->i<>4 ->i<>5 ->i<>6 ->forall w,gas_cell s tab(8*i)=Word w ->leaf_table_slot t hp(8*i)w).
{ intros i I I4 I5 I6 w V;split;[rewrite(proj2 Mt);apply heap_word_access;change scratchStart with (w2n heap_limit);
try (rewrite frame_slot_offset by(pose proof(w2n_lt keys);lia);lia);apply aligned_offset;[exact Al|lia|pose proof(w2n_lt keys);lia]|].
unfold gas_cell;rewrite Header by assumption;exact V. }
assert(Node:=image_node_cells s t (array_nodes a)nodes cap Mt ltac:(lia) ltac:(change scratchStart with (w2n heap_limit);lia) An NC).
assert(Order:=image_order_slots s t(array_order a)ord cap OC).
assert(Bits:=image_key_bits s t(array_keys a)keys cap lanes size M Mt Endian Akeys Ak ltac:(lia) ltac:(change scratchStart with (w2n heap_limit);nia)
ltac:(lia) ltac:(change scratchStart with (w2n heap_limit);nia) Sz KC).
assert(Span:w2n ord+(cap+1)*8<=w2n stop)by lia.
exists keys,nodes,ord,stop;split;[exact R|split;[exact Stop|split;[apply aligned_align|split;[exact(proj2 Ofit)|split;[exact(conj B(conj Ak(conj An(conj Ao Span))))|split;[|exact Older]]]]]].
assert(Slot:forall i v,i<11 ->i<>4 ->i<>5 ->i<>6 ->leaf_table_slot s tab(8*i)v ->leaf_table_slot t hp(8*i)v).
{ intros i v A D E G [_ V];exact(HeaderCell i A D E G v V). }
assert(Len':leaf_table_slot t hp 0(n2w size))by exact(Slot 0 _ eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Len).
assert(S':leaf_table_slot t hp 8(n2w(8*lanes)))by exact(Slot 1 _ eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Str).
assert(C':leaf_table_slot t hp 24 pos)by exact(Slot 3 _ eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Count).
assert(KeySpace:w2n keys+(cap+1)*(8*lanes)<=w2n nodes)by nia.
split;[exact(conj Ranges(conj Kstart(conj KeySpace(conj Pc(conj Sz(conj Len'(conj S'(conj KP(conj NP(conj C' OP))))))))))|].
assert(Head':node_header t hp(pool_head slots)next cap(8*lanes)).
{ intros off v Case;pose proof(Head off v Case)as P;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];
first[exact(Slot 9 _ eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) P)|
exact(Slot 8 _ eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) P)|
exact(Slot 10 _ eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) P)|exact S']. }
split;[exact Head'|split].
- destruct Pool as(Free & ND & All & Links);split;[apply Head';left;reflexivity|split;[exact ND|split;[exact All|]]].
apply(moved_pool_links s t (array_nodes a)nodes slots Links);intros i In;rewrite Forall_forall in All;pose proof(proj1(All i In)).
exact(proj1(Node i 0 ltac:(lia)(or_introl eq_refl))).
- split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
destruct Shape as[(Z & Empty & None)|(Pos & root & tag & (Idx & Part & Prefix) & Journal)].
+ left;split;[exact Z|split;[|exact None]];exact(proj2(HeaderCell 7 eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ Empty)).
+ right;split;[exact Pos|exists root,tag];destruct Idx as(_ & _ & _ & _ & _ & _ & Root & Tree & Rows).
assert(Root':leaf_table_slot t hp 56 root)by exact(Slot 7 _ eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Root).
split.
2:{ destruct strong;[|exact Logic.I];destruct Journal as(Parents & OrderIx);split.
- apply(copied_journal_parents s (memory t)(array_nodes a)nodes root _ live tag Parents (proj1 Tree)(proj1(proj2 Tree))).
intros i off Alive In;pose proof(Bound i Alive);exact(proj1(Node i off ltac:(lia) In)).
- apply(copied_journal_order s t (array_nodes a)nodes(array_order a)ord pos _ live tag OrderIx);
[intros;apply Order;lia|intros i Alive;pose proof(Bound i Alive);exact(proj1(Node i 16 ltac:(lia) ltac:(cbn;auto)))]. }
split.
* split;[exact Ranges|split;[exact Pc|split;[exact Len'|split;[exact C'|split;[exact NP|split;[exact OP|split;[exact Root'|split]]]]]]].
-- apply(rollback_tree_lane_transfer s t (array_nodes a)nodes _ _ _ _ _ Tree);intros i off Alive In;pose proof(Bound i Alive).
destruct(Node i off ltac:(lia) In);auto.
-- intros j J;destruct(Rows j J)as(i & Mem & Alive);exists i;split;[rewrite Order by lia;exact Mem|exact Alive].
* pose proof(proj1 Tree)as Tree0;rewrite word_mul_n2w in Tree0.
apply(transport_key_invariants s t(array_nodes a)nodes(n2w(size*8))live tag Tree0
(fun i=>slot_address(array_keys a)i(8*lanes))(fun i=>slot_address keys i(8*lanes)));
[| |exact Part|exact Prefix].
-- intros i side Alive _;pose proof(Bound i Alive);unfold node_word;destruct side;
[rewrite(proj1(Node i 16 ltac:(lia) ltac:(cbn;auto)))|rewrite(proj1(Node i 8 ltac:(lia) ltac:(cbn;auto)))];reflexivity.
-- intros i q Alive _ Cut;pose proof(Bound i Alive);apply Bits;[lia|rewrite w2n_n2w in Cut;pose proof(N.Div0.mod_le (size*8)(dimword 64));lia].
Qed.

Lemma source_cache_shape {F}(strong:bool)(s:state 64 F)hp row:
reusable_instance_ready s hp row ->(if strong then linked_or_empty s row else True) ->
exists pos next live slots,cache_row_shape strong s row pos next live slots.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bound & Shape).
destruct strong.
- intros[Empty|(p & n & ls & tag & free & root & Pos & L & H & P & B & N & V & (Idx & Parents & Rows) & Part & Prefix)].
+ exists pos,next,live,slots;split;[exact Lay|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|]]]]]].
destruct Shape as[E|(_ & root & tag & Idx & _)];[left;exact E|exfalso].
destruct Idx as(_ & _ & _ & _ & _ & _ & [_ Cell] & (_ & Root & _) & _).
unfold root_known_empty in Empty;rewrite Empty in Cell;injection Cell as <-;specialize(Bound _ Root);change(w2n(n2w 0:word 64))with 0 in Bound;lia.
+ exists p,n,ls,free;split;[exact L|split;[exact H|split;[exact P|split;[exact B|split;[exact N|split;[exact V|]]]]]].
right;split;[exact Pos|exists root,tag;exact(conj(conj Idx(conj Part Prefix))(conj Parents Rows))].
- intros _;exists pos,next,live,slots;split;[exact Lay|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|]]]]]].
destruct Shape as[E|(P & root & tag & Ix)];[left;exact E|right;split;[exact P|exists root,tag;exact(conj Ix Logic.I)]].
Qed.

Theorem returned_cache_ownership {F}(strong:bool)(s t:state 64 F)hp row ret:
mapped s ->reusable_instance_ready s hp row ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "t")(table_address row) ->evaluate(function_body guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
(if strong then linked_or_empty s row else True) ->
exists keys nodes ord stop,ret=ValWord hp /\heap_ptr_at t stop /\aligned 3 stop /\w2n stop<=w2n heap_limit /\
let copied:=copied_cache_row row hp keys nodes ord in
reusable_instance_ready t stop copied /\(if strong then linked_or_empty t copied else True) /\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros M Ready H Al L T Run Mode.
destruct(source_cache_shape strong s hp row Ready Mode)as(pos & next & live & slots & Input).
destruct(relocated_cache_shape strong s t hp row ret pos next live slots M Ready H Al L T Run Input)as(keys & nodes & ord & stop & R & Stop & Az & E & (B & Ak & An & Ao & End) & (Lay & Head & Pool & Bal & Nx & Bound & Shape) & Old).
destruct Ready as(_ & Width & Wide & Min & _).
exists keys,nodes,ord,stop;split;[exact R|split;[exact Stop|split;[exact Az|split;[exact E|split]]]].
- split;[exact B|split;[exact Width|split;[exact Wide|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]]]]]].
exists pos,next,live,slots;split;[exact Lay|split;[exact Head|split;[exact Pool|split;[exact Bal|split;[exact Nx|split;[exact Bound|]]]]]].
destruct Shape as[Empty|(Pos & root & tag & Ix & J)];[left;exact Empty|right;split;[exact Pos|exists root,tag;exact Ix]].
- split;[|exact Old];destruct strong;[|exact Logic.I].
destruct Shape as[(_ & Empty & _)|(Pos & root & tag & (Idx & Part & Prefix) & Parents & Rows)];[left;exact Empty|right].
exists pos,next,live,tag,slots,root;split;[exact Pos|exact(conj Lay(conj Head(conj Pool(conj Bal(conj Nx(conj Bound(conj(conj Idx(conj Parents Rows))(conj Part Prefix))))))))].
Qed.
End Qz1231.

Module Qz1232.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import extra.
Import Qz1231 Qzd78 Qzd6c Qz9fd Qz9fa Qz9f7 Qze1d Qze15 Qz2f9 Qz7f Qz100d Qz7e Qz100e Qzdb Qz67b Qz1227 Qz680.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_cache_copy:prog 64:=match function_body guestFn_compute_state_root with DecCall _ _ _ _ q=>q|_=>Skip end.
Local Example copy_decl:FLOOKUP guest_table(strlit "htab_copy")=Some([(strlit "t",One)],(function_body guestFn_htab_copy,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma ready_same_memory {F}(s t:state 64 F)hp row:
reusable_instance_ready s hp row ->memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->reusable_instance_ready t hp row.
Proof.
intros(Base & Width & Wide & Content) D End Mem;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes row) _ Content (N.le_refl _) Width eq_refl D End).
intros;now rewrite Mem.
Qed.
Local Lemma binding_path {F} k sh f args tail (s caller:state 64 F) target:
target<>DecCall k sh f args tail ->lreach(DecCall k sh f args tail)s target caller ->
exists body ls rt val z,Qz7e.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let u:=set_var k val(set_locals(locals s)z)in
lreach(DecCall k sh f args tail)s tail u /\lreach tail u target caller.
Proof.
intros Diff Visit;destruct(lreach_first _ _ _ _ Visit)as[(Eq & _)|(q & u & Edge & Tail)];[contradiction|].
inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[exact(lrs _ _ _ _ _ _(lr0 _ _) Edge)|eassumption]]].
Qed.
Theorem reached_cache_ownership (strong:bool) {F}(s caller:state 64 F)hp row bs target:
(if strong then linked_or_empty s row else True) ->mapped s ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->reusable_instance_ready s hp row ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->leaf_table_slot s bs 72(table_address row) ->
target<>function_body guestFn_compute_state_root ->lreach(function_body guestFn_compute_state_root)s target caller ->
exists u copied stop,table_address copied=hp /\table_bytes copied=table_bytes row /\has_word u(strlit "cache")hp /\
mapped u /\heap_ptr_at u stop /\aligned 3 stop /\w2n stop<=w2n heap_limit /\reusable_instance_ready u stop copied /\(if strong then linked_or_empty u copied else True) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\lreach(function_body guestFn_compute_state_root)s after_cache_copy u /\lreach after_cache_copy u target caller.
Proof.
intros Link M H Al L Ready Bs [Dom Slot] Inside Visit.
assert(Arg:eval s(gas_load(strlit "bs")72)=Some(ValWord(table_address row))).
{ unfold gas_load;cbn[eval];rewrite(gas_address_eval _ _ _ _ Bs);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _);[unfold gas_cell in Slot;rewrite Slot;reflexivity|contradiction]. }
destruct(binding_path _ _ _ _ _ s caller target Inside Visit)as(body & ls & rt & val & z & (vs & Args & Lookup & _) & Body & Step & Tail).
change(OPT_MMAP(eval s)[gas_load(strlit "bs")72]=Some vs)in Args;cbn[OPT_MMAP]in Args;rewrite Arg in Args;injection Args as <-.
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ copy_decl Lookup)as(q & [= <-] & T & ->).
set(en:=set_locals ls(dec_clock s))in *.
assert(Ren:reusable_instance_ready en hp row)by exact(ready_same_memory s en hp row Ready eq_refl eq_refl eq_refl).
assert(Len:if strong then linked_or_empty en row else True).
{ destruct strong;[exact(proj2(truncate_row_data s en hp row eq_refl eq_refl eq_refl(conj Ready Link)))|exact Logic.I]. }
destruct(returned_cache_ownership strong en z hp row val M Ren H Al L T Body Len)
as(keys & nodes & ord & stop & -> & Hz & Az & Limit & Rc & Journal & Old).
set(u:=set_var(strlit "cache")(ValWord hp)(set_locals(locals s)z))in *.
exists u,(copied_cache_row row hp keys nodes ord),stop;split;[reflexivity|split;[reflexivity|split]].
- unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(J:if strong then linked_or_empty u(copied_cache_row row hp keys nodes ord) else True).
{ destruct strong;[exact(proj2(truncate_row_data z u stop _ eq_refl eq_refl eq_refl(conj Rc Journal)))|exact Logic.I]. }
exact(conj(mapped_preserved _ _ _ _ Body M)(conj Hz(conj Az(conj Limit(conj
(ready_same_memory z u stop _ Rc eq_refl eq_refl eq_refl)(conj J(conj Old(conj Step Tail)))))))).
Qed.


Import Qz101c.
Lemma replay_cache_local {F}(u s:state 64 F)hp q:
has_word u(strlit "cache")hp ->lreach after_cache_copy u q s ->has_word s(strlit "cache")hp.
Proof.
intros Addr Site;unfold has_word;rewrite(lreach_lkeep (strlit "cache")after_cache_copy u q s ltac:(vm_compute;reflexivity) Site);exact Addr.
Qed.

Lemma earlier_region_separated_from_cache {F}(s:state 64 F)hp row base bytes word:
reusable_instance_ready s hp row ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n(table_address row) ->
contained_word base bytes word ->separated_row_word hp row word.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & Top & pos & nx & live & slots & ((Tn & No & Eo) & Tk & Kn & _) & _) Low Size Early Word.
exists base,bytes;split;[exact Low|split;[exact Size|split;[lia|split;[|exact Word]]]].
unfold table_outside_segment,segment_apart;repeat split;left;lia.
Qed.
End Qz1232.

Module Qz1233.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz466 Qz461 Qz465 Qz387 Qz7e Qz19d Qz31f Qz45f Qz51 Qz5 Qz100d Qz6f Qz45b Qz460.


Open Scope N_scope.
Local Opaque evaluate guest_table.

Definition neutral_statement(p:prog 64):bool:=
match p with
| Skip | Assign Local _ _ | panLang.Return _ | Raise _ _=>true
| _=>false
end.

Definition preserves_lexical_invocation {F}(root:prog 64)(start:state 64 F)
(P:state 64 F->Prop) site f args:=
forall s body ls rt r t,lreach root start site s ->P s ->
Qz7e.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->P t.

Lemma lexical_invocation_from_reached {F} root(start:state 64 F) P site f args:
preserves_invocation root start P site f args ->
preserves_lexical_invocation root start P site f args.
Proof.
intros Frame s body ls rt r t At.
exact(Frame s body ls rt r t(lreach_reached _ _ _ _ At)).
Qed.

Section LexicalInvariant.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,memory_globals t=memory_globals s ->P s ->P t.
Hypothesis code_start:code start=guest_table.
Variable callee:funname->bool.
Hypothesis calls:forall p f args,callee f=true ->calls_here p f args ->
preserves_lexical_invocation root start P p f args.

Local Definition preserves_lexical_phrase p:=
forall s r t,lreach root start p s ->P s ->evaluate(p,s)=(r,t) ->launch_flow r ->P t.

Local Lemma neutral_statement_sound p:
neutral_statement p=true ->preserves_lexical_phrase p.
Proof.
intros Check s r t At Own Run _.
assert(Read:read_only(fun _=>false)p=true).
{ destruct p;cbn[neutral_statement]in Check;try discriminate Check;
cbn[Qz51.read_only Qz50.read_only];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false)).
{ unfold read_env;intros f Impossible;discriminate Impossible. }
exact(same s t(read_only_sound _ NoCalls p Read s t r (lreach_code _ _ _ _ code_start At) Run)Own).
Qed.

Local Lemma preserves_lexical_while g p:
ordinary_with_bytes p=true ->preserves_lexical_phrase p ->preserves_lexical_phrase(While g p).
Proof.
intros Safe Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try solve[injection Run as <- <-;contradiction].
destruct(negb _)eqn:On;[|injection Run as <- <-;exact Own].
destruct(clock s=?0)eqn:Tick;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
pose proof(lrs _ _ _ _ _ _ At(l_wbody g p s w G Nz Tick))as Inside.
pose proof(same s (dec_clock s) eq_refl Own)as Entry.
destruct(evaluate(p,dec_clock s))as[[v|]u]eqn:B.
- pose proof(byte_flow_sound p Safe _ _ _ B)as Ord;destruct v;try contradiction;
injection Run as <- <-;exact(Body _ _ _ Inside Entry B Flow).
- assert(L:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ B);cbn[clock dec_clock set_clock]in *;lia).
exact(IH(clock u)L u eq_refl r t(lrs _ _ _ _ _ _ At(l_wnext g p s w None u G Nz Tick B(or_introl eq_refl)))
(Body _ _ _ Inside Entry B Logic.I)Run Flow).
Qed.

Local Lemma preserves_lexical_bound key sh f args p:
preserves_lexical_invocation root start P(DecCall key sh f args p)f args ->
preserves_lexical_phrase p ->preserves_lexical_phrase(DecCall key sh f args p).
Proof.
intros Call Tail s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,_))as[[ret|]u]eqn:B in Run;[destruct ret as[| | | |value|tag exn|evt]|];
try solve[injection Run as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Shape in Run;[|injection Run as <- <-;contradiction].
apply andb_true_iff in Shape as(A & C);apply bool_decide_spec in A,C.
lazymatch type of Run with context[evaluate(p,?st)]=>set(next:=st)in Run end.
destruct(evaluate(p,next))as[o v]eqn:Post in Run;injection Run as <- <-.
pose proof(lrs _ _ _ _ _ _ At(l_cont key sh f args p s body ls rt value u Enter B A C))as AtNext.
apply(same v);[reflexivity|].
exact(Tail next o v AtNext (same u next eq_refl(Call _ _ _ _ _ _ At Own Enter B Logic.I))Post Flow).
- injection Run as <- <-;apply(same u);[reflexivity|exact(Call _ _ _ _ _ _ At Own Enter B Flow)].
Qed.

Local Lemma preserves_lexical_plain dst f args:
local_destination dst=true ->
preserves_lexical_invocation root start P(panLang.Call(Some(dst,None))f args)f args ->
preserves_lexical_phrase(panLang.Call(Some(dst,None))f args).
Proof.
intros Local Call s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:Lookup in Run;[|injection Run as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,_))as[[ret|]u]eqn:B in Run;[destruct ret as[| | | |value|tag exn|evt]|];
try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|].
pose proof(Call _ _ _ _ _ _ At Own Enter B Logic.I)as Frame.
destruct dst as[[[|]key]|];try discriminate Local;try destruct(is_valid_value _ _ _ _)in Run;
injection Run as <- <-;match goal with |-P ?z=>exact(same u z eq_refl Frame) end.
- injection Run as <- <-;apply(same u);[reflexivity|exact(Call _ _ _ _ _ _ At Own Enter B Flow)].
Qed.

Local Lemma lexical_check_sound p:
invariant_check neutral_statement callee p=true ->preserves_lexical_phrase p.
Proof.
induction p.
all:cbn[invariant_check neutral_statement].
all:try lazymatch goal with |- false=true -> _=>intro Check;discriminate Check end.
all:try lazymatch goal with |- true=true -> preserves_lexical_phrase ?leaf =>
intro Check;exact(neutral_statement_sound leaf Check) end.
all:try lazymatch goal with |- context[match ?place with Local=>_ | Global=>_ end] =>
destruct place;intro Check;[apply neutral_statement_sound;reflexivity|discriminate Check] end.
- intros Safe st r t At Own Run Flow;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[v|]eqn:Ev in Run;[|injection Run as <- <-;contradiction].
destruct(bool_decide _)eqn:Shape in Run;[apply bool_decide_spec in Shape|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(en:=st)in Run end.
destruct(evaluate(p,en))as[o u]eqn:Body in Run;injection Run as <- <-.
apply(same u);[reflexivity|].
exact(IHp Safe en o u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ _ Ev Shape))(same st en eq_refl Own)Body Flow).
- rewrite andb_true_iff;intros(A & B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
pose proof(lrs _ _ _ _ _ _ At(l_seql p1 p2 s))as Left.
destruct(evaluate(p1,s))as[[x|]u]eqn:L in Run.
+ injection Run as <- <-;exact(IHp1 A s _ u Left Own L Flow).
+ exact(IHp2 B u r t(lrs _ _ _ _ _ _ At(l_seqr p1 p2 s u L))(IHp1 A s None u Left Own L Logic.I)Run Flow).
- rewrite andb_true_iff;intros(A & B)s r t At Own Run Flow.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[[[w]| |]|]eqn:V in Run;try solve[injection Run as <- <-;contradiction].
pose proof(lrs _ _ _ _ _ _ At(l_branch e p1 p2 s w V))as On.
destruct(negb _)in Run,On;[exact(IHp1 A s r t On Own Run Flow)|exact(IHp2 B s r t On Own Run Flow)].
- rewrite andb_true_iff;intros(K & B);apply preserves_lexical_while;[exact K|auto].
- lazymatch goal with |- (match ?kind with _=>_ end)=true -> _ =>
destruct kind as[[dst[handler|]]|] end.
+ intro Check;discriminate Check.
+ rewrite andb_true_iff;intros(L & K).
apply preserves_lexical_plain;[exact L|apply calls;[exact K|split;reflexivity]].
+ intro Check;discriminate Check.
- rewrite andb_true_iff;intros(K & Q);apply preserves_lexical_bound;[apply calls;[exact K|split;reflexivity]|auto].
Qed.

Theorem reflected_lexical_invariant q t:
invariant_check neutral_statement callee root=true ->
P start ->lreach root start q t ->P t.
Proof.
intros Check Init At.
assert(Both:invariant_check neutral_statement callee q=true /\P t).
{ induction At as[|p s q t At(Q & Own)Edge];[auto|].
destruct Edge;cbn[invariant_check neutral_statement]in Q;repeat rewrite andb_true_iff in Q.
- exact(conj Q(same s (set_var x val s) eq_refl Own)).
- exact(conj(proj1 Q)Own).
- destruct Q as[A B];exact(conj B(lexical_check_sound p A s None u(lrs _ _ _ _ _ _ At(l_seql p q s))Own H Logic.I)).
- destruct Q as[A B];destruct(negb _);now split.
- exact(conj(proj2 Q)(same s (dec_clock s) eq_refl Own)).
- destruct Q as[Ord B];split;[cbn[invariant_check neutral_statement];now rewrite Ord,B|].
destruct H3 as[Normal|Next];rewrite ?Normal,?Next in H2.
+ exact(lexical_check_sound p B (dec_clock s) None u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1))
(same s (dec_clock s) eq_refl Own)H2 Logic.I).
+ pose proof(byte_flow_sound p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- destruct Q as[Ready Later];split;[exact Later|].
apply(same u (set_var key val(set_locals(locals s)u)) eq_refl).
exact(calls(DecCall key sh f args q)f args Ready(conj eq_refl eq_refl)
s body ls rt (Some(panSem.Return val))u At Own H H0 Logic.I). }
exact(proj2 Both).
Qed.
End LexicalInvariant.
End Qz1233.

Module Qz1234.
Import Base Classical.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz2f4 Qz100d Qz101c Qz7e Qz19d Qz31f Qz5 Qz3.

Local Definition state_replay_body:=function_body guestFn_compute_state_root.
Local Definition no_mark(_:prog 64):=false.
Local Definition outside_replay :=
fun f=>negb(existsb(fun g=>bool_decide(f=g))(map strlit
["compute_state_root";"execute_block";"run_attempt";"attempt_l1";"attempt_l2";
"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"verify_stateless_new_payload";"main"])).
Local Definition no_constructor_call(p:prog 64):bool:=
match allcalls(strlit "mpt_from_witness")p with []=>true|_=>false end.
Local Definition replay_callee_check(d:funname*(list(varname*shape)*(prog 64*shape))) :=
negb(outside_replay(fst d)) || no_constructor_call(fst(snd(snd d))).

Local Example replay_call_closure:
forallb(excluded_entry no_mark outside_replay)(functions guestAst)=true /\
excludes_site no_mark outside_replay state_replay_body=true /\
forallb replay_callee_check(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guestAst.

Local Lemma replay_lookup_allows_no_constructor f ps p sh:
FLOOKUP guest_table f=Some(ps,(p,sh)) ->
outside_replay f=true ->allcalls(strlit "mpt_from_witness")p=[].
Proof.
intros Lookup Allowed.
unfold guest_table in Lookup;rewrite FLOOKUP_FUPDATE_LIST in Lookup.
destruct(ALOOKUP _ _)as[v|]eqn:Find;[|discriminate Lookup].
injection Lookup as ->.
apply ALOOKUP_In in Find;apply List.in_rev in Find.
pose proof(proj1(forallb_forall _ _)(proj2(proj2 replay_call_closure))_ Find)as Pass.
unfold replay_callee_check in Pass;cbn[fst snd]in Pass;rewrite Allowed in Pass.
unfold no_constructor_call in Pass.
destruct(allcalls(strlit "mpt_from_witness")p)eqn:Calls;[reflexivity|discriminate Pass].
Qed.

Local Opaque evaluate guest_table.

Theorem replay_constructor_in_local_activation {F}(en site:state 64 F) q args:
code en=guest_table ->
reached state_replay_body en q site ->
calls_here q(strlit "mpt_from_witness")args ->
lreach state_replay_body en q site.
Proof.
intros Code Visit Here.
destruct(activation_split _ _ _ _ Visit)
as[Local|(p & s & f & actual & b & ls & sh & Route & Call & Enter & Path)];[exact Local|].
destruct replay_call_closure as(Closed & Base & _).
assert(Safe:forall p u,reached state_replay_body en p u ->excludes_site no_mark outside_replay p=true).
{ intros cmd u Trace;induction Trace;[exact Base|].
exact(exclusion_step _ _ Closed _ _ _ _ (path_code _ _ Code _ _ Trace) H IHTrace). }
pose proof(Safe _ _ Route)as Pass.
assert(Allowed:outside_replay f=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[<- _];
try destruct o as[[dst [[tag [key handler]]|]]|];
cbn[excludes_site no_mark negb]in Pass;repeat rewrite andb_true_iff in Pass;tauto. }
destruct Enter as(vs & _ & Lookup & _).
unfold lookup_code in Lookup;rewrite(path_code _ _ Code _ _ Route)in Lookup.
destruct(FLOOKUP guest_table f)as[[ps [body ret]]|]eqn:Found;[|discriminate Lookup].
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(allcalls_reach _ _ _ _ _ _ Path Here)as Mentioned.
rewrite(replay_lookup_allows_no_constructor f ps body ret Found Allowed)in Mentioned.
contradiction.
Qed.
End Qz1234.

Module Qz1235.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1233 Qz466 Qz461 Qz1234 Qz100d Qz31f Qz7e Qz19d Qz51 Qz5 Qz1 Qz3 Qz40a.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Definition replay_call_family(f:funname):bool:=
List.existsb(fun name=>bool_decide(f=name))(List.map strlit
["htab_copy";"htab_new";"htab_item";"htab_has";"htab_set";"ws_storage_root_of";
"mpt_from_witness";"alloc";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";
"memcpy";"mpt_set";"mpt_root";"ws_get_account_optional";"htab_get";
"encode_account";"cache_get_root"]).

Example replay_invariant_checked:
invariant_check neutral_statement replay_call_family replay_body=true.
Proof. vm_compute;reflexivity. Qed.

Definition replay_registry_interval {F}(en:state 64 F)(ws:word 64)(hi:N)(s:state 64 F):Prop:=
allocated_through(w2n ws)(globals s) /\
forall a,hi<=w2n a ->w2n a+8<=w2n ws ->memory s a=memory en a.

Lemma replay_registry_interval_frame {F}(en s t:state 64 F) ws hi:
memory_globals t=memory_globals s ->
replay_registry_interval en ws hi s ->replay_registry_interval en ws hi t.
Proof.
intros Frame Own;unfold replay_registry_interval.
rewrite(f_equal fst Frame:memory t=memory s),(f_equal snd Frame:globals t=globals s).
exact Own.
Qed.

Definition replay_registry_call_frames {F}(en:state 64 F) ws hi:Prop:=
forall p f args,replay_call_family f=true ->calls_here p f args ->
preserves_lexical_invocation replay_body en (replay_registry_interval en ws hi) p f args.

Theorem replay_registry_at_constructor {F}(en site:state 64 F) ws hi q args:
code en=guest_table ->allocated_through(w2n ws)(globals en) ->
replay_registry_call_frames en ws hi ->
reached replay_body en q site ->calls_here q(strlit "mpt_from_witness")args ->
replay_registry_interval en ws hi site.
Proof.
intros Code Alloc Calls At Here.
pose proof(replay_constructor_in_local_activation en site q args Code At Here)as Local.
refine(reflected_lexical_invariant replay_body en (replay_registry_interval en ws hi)
(fun s t Frame Own=>replay_registry_interval_frame en s t ws hi Frame Own) Code replay_call_family Calls q site _ _ Local).
- exact replay_invariant_checked.
- exact(conj Alloc(fun _ _ _=>eq_refl)).
Qed.
End Qz1235.

Module Qz1236.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz1225 Qz2f9 Qz2a0 Qz50 Qz191 Qz7e Qz19d Qz5 Qz3 Qz1 Qz17 Qz7 Qz162 Qz4b Qz63.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem returning_copied_allocation {F}(s t:state 64 F) key de se tail hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
(forall(z:state 64 F)v,eval(set_var key v(set_locals(locals s)z))de=eval s de) ->
evaluate(DecCall key One(strlit "alloc")[de]
(Seq(discard "memcpy"[Var Local key;se;de])tail),s)=(Some(panSem.Return ret),t) ->
exists n u last,eval s de=Some(ValWord n) /\
mapped u /\heap_ptr_at u(heap_next hp n) /\w2n hp+w2n n<=w2n(heap_next hp n) /\
w2n(heap_next hp n)<=w2n heap_limit /\
globals u=(globals s |+ (strlit "heap_ptr",ValWord(heap_next hp n))) /\
locals u=(locals s |+ (key,ValWord hp)) /\
(forall a,w2n a+8<=w2n hp ->memory u a=memory s a) /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\state_frame t=state_frame last.
Proof.
intros Map Heap Limit Size Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & sh & value & allocated & done_ & Args & Lookup & Alloc & After & ->).
rewrite(proj1 Map)in Lookup.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup)
as(n & -> & Nloc & ->).
assert(Nval:eval s de=Some(ValWord n)).
{ cbn[OPT_MMAP]in Args;destruct(eval s de)as[z|]eqn:E in Args;[|discriminate Args].
injection Args as <-;exact E. }
destruct(heap_alloc_return (set_locals ls(dec_clock s)) allocated n value (proj1 Map) Nloc Alloc)
as(p & Old & Space & Top & -> & Memory & Globals).
change(heap_ptr_at s p)in Old;unfold heap_ptr_at in Old,Heap;rewrite Heap in Old;injection Old as <-.
specialize(Space Limit).
set(before:=set_var key(ValWord hp)(set_locals(locals s)allocated))in *.
destruct(returning_sequence (discard "memcpy"[Var Local key;se;de]) tail before done_ ret
eq_refl After)as(u & Copy & TailRun).
assert(Mb:mapped before)by exact(mapped_preserved _ _ _ _ Alloc Map).
assert(Destination:eval before(Var Local key)=Some(ValWord hp)).
{ unfold before;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide(key=key));[reflexivity|contradiction]. }
assert(Length:eval before de=Some(ValWord n))by(unfold before;now rewrite Size,Nval).
destruct(returning_copy_keeps_older_words before u _ _ _ hp n Mb Destination Length ltac:(lia) Copy)
as(Frame & Writes).
assert(Gu:globals u=(globals s |+ (strlit "heap_ptr",ValWord(heap_next hp n))))by exact(eq_trans Frame Globals).
exists n,u,done_;split;[exact Nval|split;[exact(mapped_preserved _ _ _ _ Copy Mb)|split]].
- unfold heap_ptr_at;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- split;[exact Space|split;[exact Top|split;[exact Gu|]]].
split.
+ rewrite(discard_call_locals _ _ _ _ Copy);reflexivity.
+ split;[|exact(conj TailRun eq_refl)].
intros a OldCell;rewrite Writes by exact OldCell;exact(f_equal(fun m=>m a)Memory).
Qed.
End Qz1236.

Module Qz1237.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1236 Qz1 Qz3 Qz5 Qz19d Qz7e Qz50 Qz17 Qz2a0 Qz49 Qz70 Qz46 Qz4d Qz162 Qz4b.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition copied_record_store off key:prog 64:=
Store(Op asm.Add[Var Local(strlit "n");Const(n2w off)])(Var Local(strlit key)).

Local Lemma copied_record_store_frame {F}(s t:state 64 F) base off key:
mapped s ->has_word s(strlit "n")base ->w2n base+off<dimword 64 ->
evaluate(copied_record_store off key,s)=(None,t) ->
mapped t /\globals t=globals s /\locals t=locals s /\
forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Map N Fit Run.
split;[exact(mapped_preserved _ _ _ _ Run Map)|].
destruct(store_keeps_bindings _ _ _ _ Run)as(Local & Global).
split;[exact Global|split;[exact Local|]].
intros a Older.
eapply(store_above s t _ _ (base+n2w off)%w (w2n base) Map);[| |exact Run|lia].
- cbn[eval OPT_MMAP];rewrite N.
change(Some(ValWord(base+(n2w off+n2w 0))%w)=Some(ValWord(base+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite frame_slot_offset by exact Fit;lia.
Qed.

Local Definition copy_region_size stride:exp 64:=
Panop Mul[Op asm.Add[Var Local(strlit "nodecap");Const(n2w 1)];stride].

Local Ltac copy_length_same :=
intros z value;cbn[copy_region_size eval OPT_MMAP set_var set_locals locals];
rewrite ?FLOOKUP_UPDATE;reflexivity.

Theorem returning_table_copy_older_words {F}(s t:state 64 F) hp ret:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
evaluate(function_body guestFn_htab_copy,s)=(Some(panSem.Return ret),t) ->
exists next,ret=ValWord hp /\heap_ptr_at t next /\w2n hp+88<=w2n next<=w2n heap_limit /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Map Heap Limit Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(cap & finished1 & _ & Body1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Body1)as(stride & finished2 & _ & Body2 & ->).
set(en:=set_var(strlit "stride")stride(set_var(strlit "nodecap")cap s))in *.
destruct(returning_copied_allocation en finished2 (strlit "n")(Const(n2w 88)) _ _ hp ret Map Heap Limit
ltac:(copy_length_same)Body2)as(n0 & header & last0 & N0 & Mh & Hh & G0 & C0 & Gh & Lh & Wh & Rest0 & Exit0).
change(Some(ValWord(n2w 88:word 64))=Some(ValWord n0))in N0;injection N0 as <-.
set(hp1:=heap_next hp(n2w 88))in *.
change(w2n(n2w 88:word 64))with 88 in G0.
assert(Header:has_word header(strlit "n")hp)by(unfold has_word;rewrite Lh,FLOOKUP_UPDATE;reflexivity).
destruct(returning_copied_allocation header last0 (strlit "keys")(copy_region_size(Var Local(strlit "stride"))) _ _ hp1 ret Mh Hh C0
ltac:(copy_length_same)Rest0)as(n1 & keys & last1 & _ & Mk & Hk & G1 & C1 & Gk & Lk & Wk & Rest1 & Exit1).
set(hp2:=heap_next hp1 n1)in *.
assert(HkN:has_word keys(strlit "n")hp)by(unfold has_word;rewrite Lk,FLOOKUP_UPDATE;exact Header).
destruct(returning_sequence (copied_record_store 32 "keys") _ keys last1 ret eq_refl Rest1)
as(keys_written & PutK & Follow1).
destruct(copied_record_store_frame keys keys_written hp 32 "keys" Mk HkN ltac:(pose proof(w2n_lt hp1);lia) PutK)
as(Mk' & Gk' & Lk' & Wk').
assert(Hk':heap_ptr_at keys_written hp2)by(unfold heap_ptr_at;now rewrite Gk').
destruct(returning_copied_allocation keys_written last1 (strlit "nodes")(copy_region_size(Const(n2w 32))) _ _ hp2 ret Mk' Hk' C1
ltac:(copy_length_same)Follow1)as(n2 & nodes & last2 & _ & Mn & Hn & G2 & C2 & Gn & Ln & Wn & Rest2 & Exit2).
set(hp3:=heap_next hp2 n2)in *.
assert(HnN:has_word nodes(strlit "n")hp)by(unfold has_word;rewrite Ln,FLOOKUP_UPDATE,Lk';exact HkN).
destruct(returning_sequence (copied_record_store 40 "nodes") _ nodes last2 ret eq_refl Rest2)
as(nodes_written & PutN & Follow2).
destruct(copied_record_store_frame nodes nodes_written hp 40 "nodes" Mn HnN ltac:(pose proof(w2n_lt hp1);lia) PutN)
as(Mn' & Gn' & Ln' & Wn').
assert(Hn':heap_ptr_at nodes_written hp3)by(unfold heap_ptr_at;now rewrite Gn').
destruct(returning_copied_allocation nodes_written last2 (strlit "order")(copy_region_size(Const(n2w 8))) _ _ hp3 ret Mn' Hn' C2
ltac:(copy_length_same)Follow2)as(n3 & order & last3 & _ & Mo & Ho & G3 & C3 & Go & Lo & Wo & Rest3 & Exit3).
set(hp4:=heap_next hp3 n3)in *.
assert(HoN:has_word order(strlit "n")hp)by(unfold has_word;rewrite Lo,FLOOKUP_UPDATE,Ln';exact HnN).
destruct(returning_sequence (copied_record_store 48 "order") _ order last3 ret eq_refl Rest3)
as(order_written & PutO & Finish).
destruct(copied_record_store_frame order order_written hp 48 "order" Mo HoN ltac:(pose proof(w2n_lt hp1);lia) PutO)
as(Mo' & Go' & Lo' & Wo').
assert(LastN:has_word order_written(strlit "n")hp)by(unfold has_word;rewrite Lo';exact HoN).
change(evaluate(panLang.Return(Var Local(strlit "n")),order_written)=(Some(panSem.Return ret),last3))in Finish.
rewrite evaluate_eqn in Finish;cbn[evaluate_body eval]in Finish;rewrite LastN in Finish.
assert(Last:ret=ValWord hp /\state_frame last3=state_frame order_written).
{ destruct(_<=?_)in Finish;[|discriminate Finish].
injection Finish as <- <-;split;reflexivity. }
destruct Last as(Returned & Exit4).
assert(Frame:state_frame last0=state_frame last3).
{ rewrite Exit1,Exit2,Exit3;reflexivity. }
exists hp4;split;[exact Returned|split].
- unfold heap_ptr_at;change(FLOOKUP(globals(state_frame finished2))(strlit "heap_ptr")=Some(ValWord hp4)).
rewrite Exit0,Frame,Exit4;change(FLOOKUP(globals order_written)(strlit "heap_ptr")=Some(ValWord hp4)).
now rewrite Go'.
- split;[lia|split].
+ intros key Other.
change(FLOOKUP(globals(state_frame finished2))key=FLOOKUP(globals s)key).
rewrite Exit0,Frame,Exit4;change(FLOOKUP(globals order_written)key=FLOOKUP(globals s)key).
rewrite Go',Go,FLOOKUP_UPDATE,Gn',Gn,FLOOKUP_UPDATE,Gk',Gk,FLOOKUP_UPDATE,Gh,FLOOKUP_UPDATE.
destruct(decide(strlit "heap_ptr"=key))as[Same|Apart];[congruence|reflexivity].
+ intros a Older.
change(memory(state_frame finished2)a=memory s a);rewrite Exit0,Frame,Exit4.
change(memory order_written a=memory s a).
rewrite Wo',Wo,Wn',Wn,Wk',Wk,Wh by lia;reflexivity.
Qed.
End Qz1237.

Module Qz1238.
Import Base.
Import Ast.
Import Qz3.
Definition lookup_scope(local:bool):=if local then function_body guestFn_ws_get_account_optional else function_body guestFn_compute_state_root.
End Qz1238.

Module Qz1239.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1235 Qz461 Qz6ac Qz1237 Qz40a Qz5d1 Qz72 Qz2f9 Qz944 Qz45b Qz17 Qz3 Qz5 Qz7e Qz19d Qz2ff Qz4b Qz63 Qz162 Qz49.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Definition replay_allocators(f:funname):bool:=
bool_decide(f=strlit "alloc") || bool_decide(f=strlit "htab_new") ||
bool_decide(f=strlit "htab_copy").

Lemma replay_allocator_names f:
replay_allocators f=true ->
f=strlit "alloc" \/f=strlit "htab_new" \/f=strlit "htab_copy".
Proof.
unfold replay_allocators;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec;tauto.
Qed.

Lemma replay_allocator_quiet f:
replay_allocators f=true ->evm_quiet_fn f=true.
Proof.
intros IsAllocator;destruct(replay_allocator_names f IsAllocator)as[H|[H|H]];
subst f;vm_compute;reflexivity.
Qed.

Lemma returning_replay_allocation {F}(s t:state 64 F) f vs pc ls sh hp ret:
replay_allocators f=true ->mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
lookup_code guest_table f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
allocated_through(w2n hp)(globals t) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Name M Heap Limit Lookup Run.
destruct(replay_allocator_names f Name)as[Alloc|[New|Copy]];subst f.
- destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Lookup)
as(bytes & _ & Input & ->).
destruct(heap_alloc_return (set_locals ls(dec_clock s)) t bytes ret (proj1 M) Input Run)
as(old & Old & Grow & Max & _ & Mem & G).
change(heap_ptr_at s old)in Old;unfold heap_ptr_at in Old,Heap;rewrite Heap in Old;injection Old as <-.
split.
+ exists(heap_next hp bytes);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|specialize(Grow Limit);lia].
+ intros a _;exact(f_equal(fun m=>m a)Mem).
- assert(Decl:FLOOKUP guest_table(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
split.
+ eapply(table_run_floor (set_locals ls(dec_clock s)) t (function_body guestFn_htab_new) _ (w2n hp)).
* vm_compute;reflexivity.
* exact M.
* exists hp;exact(conj Heap(conj(N.le_refl _)Limit)).
* exact Run.
* right;exists ret;reflexivity.
+ exact(constructor_heap_prefix (set_locals ls(dec_clock s)) t hp ret M Heap Limit Run).
- assert(Decl:FLOOKUP guest_table(strlit "htab_copy")=
Some([(strlit "t",One)],(function_body guestFn_htab_copy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
destruct(returning_table_copy_older_words (set_locals ls(dec_clock s)) t hp ret M Heap Limit Run)
as(next & _ & Next &(Room & Max) & _ & Words).
split;[exists next;split;[exact Next|lia]|exact Words].
Qed.

Import Qz1238.
Theorem scoped_replay_allocator_keeps_registry {F}(local:bool)(en:state 64 F) ws hi q f args:
mapped en ->replay_allocators f=true ->
preserves_invocation (lookup_scope local) en (replay_registry_interval en ws hi) q f args.
Proof.
intros Map Name s pc ls sh r t At ((hp & Heap & Fit & Limit) & Words) Entry Run Flow.
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct r as[[| | | |ret|tag value|evt]|];cbn[finish_or_error]in Flow;try contradiction.
- destruct Entry as(vs & _ & Lookup & _);rewrite(proj1 M)in Lookup.
destruct(returning_replay_allocation s t f vs pc ls sh hp ret Name M Heap Limit Lookup Run)
as((next & Next & Grow & Max) & Keep).
split;[exists next;split;[exact Next|lia]|].
intros a Low High;rewrite Keep by lia;exact(Words a Low High).
- subst tag.
pose proof(quiet_callee s f args pc ls sh (proj1 M)Entry (replay_allocator_quiet f Name))as Quiet.
exact(False_rect _(evm_free_sound (pc,set_locals ls(dec_clock s)) (proj1 M)Quiet _ _ Run value eq_refl)).
Qed.

Theorem replay_allocator_keeps_registry {F}(en:state 64 F) ws hi q f args:
mapped en ->replay_allocators f=true ->
preserves_invocation replay_body en (replay_registry_interval en ws hi) q f args.
Proof. exact(scoped_replay_allocator_keeps_registry false en ws hi q f args). Qed.
End Qz1239.

Module Qz123a.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1235 Qz461 Qz154 Qz1a6 Qz50 Qz51 Qz3 Qz5 Qz7e Qz19d.

Local Opaque evaluate guest_table.
Local Abbreviation replay_body:=(function_body guestFn_compute_state_root).

Definition replay_readers(f:funname):bool:=
List.existsb(fun name=>bool_decide(f=name))(List.map strlit
["htab_item";"htab_has";"htab_get";"u256_is_zero"]).

Local Definition lookup_reads(f:funname):bool:=
bool_decide(f=strlit "htab_find_leaf") || bool_decide(f=strlit "memeq").

Local Lemma lookup_reads_sound {F}:@observed_env F _ (fun s=>s) lookup_reads.
Proof.
intros f IsLookup;apply orb_true_iff in IsLookup as[Leaf|Equal];apply bool_decide_spec in Leaf || apply bool_decide_spec in Equal.
- subst f;eapply(observed_guest_body _ [(strlit "t",One);(strlit "key",One)] guestFn_htab_find_leaf One);
[vm_compute;reflexivity|exact leaf_preserves_frame].
- subst f;eapply(observed_guest_body _ [(strlit "a",One);(strlit "b",One);(strlit "n",One)] guestFn_memeq One);
[vm_compute;reflexivity|exact comparison_preserves_frame].
Qed.

Local Lemma replay_readers_sound {F}:@observed_env F _ (fun s=>s) replay_readers.
Proof.
intros f Check;unfold replay_readers in Check;cbn[List.map List.existsb]in Check.
repeat rewrite orb_true_iff in Check.
destruct Check as[Item|[Has|[Get|[Zero|Impossible]]]];try discriminate Impossible.
all:match goal with H:bool_decide(?actual=_)=true|-_=>apply bool_decide_spec in H;subst actual end.
- eapply(observed_guest_body _ [(strlit "t",One);(strlit "ordinal",One)] guestFn_htab_item (Comb[One;One;One]));
[vm_compute;reflexivity|apply pure_frame;vm_compute;reflexivity].
- eapply(observed_guest_body _ [(strlit "t",One);(strlit "key",One)] guestFn_htab_has One);
[vm_compute;reflexivity|].
exact(@read_only_observation F _ (fun s=>s) lookup_reads lookup_reads_sound
(function_body guestFn_htab_has) ltac:(vm_compute;reflexivity)).
- eapply(observed_guest_body _ [(strlit "t",One);(strlit "key",One)] guestFn_htab_get (Comb[One;One]));
[vm_compute;reflexivity|].
exact(@read_only_observation F _ (fun s=>s) lookup_reads lookup_reads_sound
(function_body guestFn_htab_get) ltac:(vm_compute;reflexivity)).
- eapply(observed_guest_body _ [(strlit "a",Comb[One;One;One;One])] guestFn_u256_is_zero One);
[vm_compute;reflexivity|apply pure_frame;vm_compute;reflexivity].
Qed.

Theorem replay_reader_memory_globals {F}(s t:state 64 F) f vs body ls rt r:
code s=guest_table ->replay_readers f=true ->
lookup_code (code s) f vs=Some(body,(ls,rt)) ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->memory_globals t=memory_globals s.
Proof.
intros Code Reader Lookup Run;rewrite Code in Lookup.
exact(f_equal (@memory_globals F)
(replay_readers_sound f Reader vs body ls rt Lookup (set_locals ls(dec_clock s)) t r Code Run)).
Qed.

Theorem replay_reader_keeps_registry {F}(en:state 64 F) ws hi q f args:
code en=guest_table ->replay_readers f=true ->
preserves_invocation replay_body en (replay_registry_interval en ws hi) q f args.
Proof.
intros Code Reader s pc ls sh r t At Own (vs & Args & Lookup & Time) Run _.
pose proof(path_code _ _ Code _ _ At)as C;rewrite C in Lookup.
pose proof(replay_readers_sound f Reader vs pc ls sh Lookup (set_locals ls(dec_clock s)) t r C Run)as Eq.
apply(replay_registry_interval_frame en s t ws hi);[exact(f_equal (@memory_globals F)Eq)|exact Own].
Qed.
End Qz123a.

Module Qz123b.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Qz1228 Qz1232 Qz1239 Qz123a Qze1d Qze55 Qz9fd Qzd6c Qz40a Qzdea Qz7e Qz1227 Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table.




Lemma replay_cache_segment_frame {F}(s t:state 64 F)hp row stop:
truncate_row s hp row ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n a,instance_segments row b n ->contained_word b n a ->memory t a=memory s a) ->truncate_row t stop row.
Proof. intros R H D B Fm;exact(cache_heap_advance t hp stop row(truncate_row_segments s t hp row R D B Fm)H). Qed.
Lemma replay_older_cache_frame {F}(s t:state 64 F)hp row stop:
truncate_row s hp row ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->truncate_row t stop row.
Proof.
intros R Grow D Byte Same;apply(replay_cache_segment_frame s t hp row stop R Grow D Byte).
intros b n a Seg Cell;destruct(proj1 R)as(Base & Width & Wide & Content).
destruct(reusable_table_contents_segments s hp _ _ _ _ Content Base Wide b n Seg)as(_ & _ & Top).
apply Same;unfold contained_word in Cell;lia.
Qed.
End Qz123b.

Module Qz123c.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1226 Qz183 Qz15b Qz1 Qz17 Qz4b Qz5 Qz3 Qz49 Qz162 Qz19d Qz2a0 Qz50 Qz63.
Import Qz15c Qz663 Qz186 Qzd6c Qz9fd Qz9f7 Qz9fa Qz9f8 Qz46 Qz4d Qz53e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Theorem earlier_item_key {F}(en t:state 64 F)fence row ordinal key value:
reusable_instance_ready en fence row ->has_word en(strlit "t")(table_address row) ->has_word en(strlit "ordinal")ordinal ->
evaluate(function_body guestFn_htab_item,en)=(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);ValWord key;value])),t) ->
w2n key+table_bytes row+7<=w2n fence.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Lay & Head & Pool & Bal & Nx & Bounds & Shape) T O Run.
destruct Lay as((_ & NR & _) & _ & KN & Pc & Size & _ & Str & K & _ & Count & Ord).
destruct(item_return_cases _ _ _ _ _ _ T O Count Run)as[Bad|(Ix & Tail)];[discriminate Bad|].
destruct Shape as[(-> & _)|(Pos & root & tag & (_ & _ & _ & _ & _ & _ & _ & _ & Rows) & _)];[change(w2n ordinal<0)in Ix;lia|].
destruct(Rows ordinal Ix)as(leaf & Read & Alive);pose proof(Bounds leaf Alive)as Bound.
destruct(item_tail_key _ _ _ _ _ _ _ _ _ T O K Str Ord Read Tail)as(v & Eq);injection Eq as -> _.
rewrite <-(n2w_w2n leaf)at 1;rewrite word_mul_n2w,frame_slot_offset.
- pose proof(N.mul_le_mono_r _ _ (table_stride row)(N.lt_le_incl _ _(N.lt_le_trans _ _ _ (proj2 Bound)(proj2 Nx))));nia.
- pose proof(w2n_lt fence);pose proof(N.mul_le_mono_r _ _ (table_stride row)(N.lt_le_incl _ _(N.lt_le_trans _ _ _ (proj2 Bound)(proj2 Nx))));nia.
Qed.
End Qz123c.

Module Qz123d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma store_step {F} de ve(s t:state 64 F) r:evaluate(panLang.Store de ve,s)=(r,t) ->
(r=Some Error /\t=s) \/(r=None /\exists dst v m,eval s de=Some(ValWord dst) /\eval s ve=Some v /\
mem_stores dst(flatten v)(memaddrs s)(memory s)=Some m /\t=set_memory m s).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s de)as[[[dst]| |]|]eqn:D;try(left;injection E as <- <-;split;reflexivity).
destruct(eval s ve)as[v|]eqn:V;[|left;injection E as <- <-;split;reflexivity].
destruct(mem_stores _ _ _ _)as[m|]eqn:M;[|left;injection E as <- <-;split;reflexivity].
right;injection E as <- <-;split;[reflexivity|exists dst,v,m;auto].
Qed.
(* A word store to ev+k, 48<=k<=224, keeps protected frame cells; it ends normally or with Error. *)
Lemma ev_store {F} k ve(s t:state 64 F) r(ev a:word 64):evaluate(panLang.Store(gas_addr(strlit "ev")k)ve,s)=(r,t) ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->48<=k ->k+8<=232 ->
frame_record ev ->hcell ev a ->
(r=Some Error \/r=None) /\memory t a=memory s a /\locals t=locals s /\globals t=globals s /\code t=code s.
Proof.
intros E Ev Vw K1 K2 Fr Ha;destruct(store_step _ _ _ _ _ E)as[(-> & ->)|(-> & dst & v & m & D & V & M & ->)];
[split;[left;reflexivity|repeat split]|].
split;[right;reflexivity|].
rewrite(gas_address_eval s _ ev k Ev)in D;injection D as <-.
destruct(Vw v V)as(w & ->).
destruct(hcell_offsets ev a Ha)as(j & -> & J).
cbn[memory set_memory locals globals code];repeat split;try reflexivity.
apply(misses_words_sound _ _ _ _ _ _(hwords_miss ev j k(flatten(ValWord w))Fr J ltac:(right;left;rewrite(eq_refl:flatten(ValWord w)=[panSem.Word w]);cbn[length];change(N.of_nat 1)with 1;lia))M).
Qed.
Lemma acall_none {F} x f args(s w:state 64 F):evaluate(panLang.Call(Some(Some(Local,x),None))f args,s)=(None,w) ->
exists b ls rt v z,entry_call s f args b ls rt /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
w=set_var x v(set_locals(locals s)z).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o z]eqn:Bb.
destruct o as[[| | | |v|tag exn|ev']|];try discriminate E.
destruct(negb _)in E;[discriminate E|].
destruct(is_valid_value _ _ _ _);[injection E as <-|discriminate E].
exists b,ls,rt,v,z;split;[exists vs;split;[exact A|split;[exact L|apply N.eqb_neq;exact Ck]]|split;[exact Bb|reflexivity]].
Qed.
Lemma seq_some {F} p q(s t:state 64 F) res:evaluate(Seq p q,s)=(Some res,t) ->
evaluate(p,s)=(Some res,t) \/exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(Some res,t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]m]eqn:P;[left;injection E as -> ->;reflexivity|right;exists m;auto].
Qed.
Lemma return_mem {F} ex(s t:state 64 F) r:evaluate(panLang.Return ex,s)=(r,t) ->memory t=memory s /\r<>None.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat(match type of E with context[match ?x with _=>_ end]=>destruct x end);
injection E as <- <-;split;try reflexivity;discriminate.
Qed.
Lemma vw_local {F}(x:state 64 F) k w:FLOOKUP(locals x)k=Some(ValWord w) ->forall v,eval x(Var Local k)=Some v ->exists w',v=ValWord w'.
Proof. intros L v V;cbn[eval]in V;rewrite L in V;injection V as <-;eexists;reflexivity. Qed.
Lemma vw_global {F}(x:state 64 F) k w:FLOOKUP(globals x)k=Some(ValWord w) ->forall v,eval x(Var Global k)=Some v ->exists w',v=ValWord w'.
Proof. intros L v V;cbn[eval]in V;rewrite L in V;injection V as <-;eexists;reflexivity. Qed.
Lemma vw_const {F}(x:state 64 F) c:forall v,eval x(Const c)=Some v ->exists w',v=ValWord w'.
Proof. intros v V;cbn[eval]in V;injection V as <-;eexists;reflexivity. Qed.
(* set_retdata keeps every protected frame cell: its stores hit ev+144/152/216 only, and its memcpy targets either the
   current return-data buffer [ev+144,+[ev+216]) (premise: below rec) or a fresh alloc(n+8) block (heap_ptr<=scratchStart<=rec). *)
Theorem set_retdata_hkeep {F}(s t:state 64 F)(ev rec nv rd cp hp ew:word 64) ret:code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord nv) ->w2n nv+40<dimword 64 ->
gas_cell s ev 144=panSem.Word rd ->gas_cell s ev 216=panSem.Word cp ->w2n rd+w2n cp<=w2n rec ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=scratchStart ->scratchStart<=w2n rec ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->frame_record ev ->w2n rec+104<=w2n ev ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,hcell ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Nfit R144 R216 Old Hp Hpl Fl Emp Fr B E a Ha.
pose proof(hcell_above ev rec a Fr B Ha)as Up;pose proof(w2n_lt rec)as Rlt.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
unfold function_body in E;cbn[guestFn_set_retdata body]in E.
destruct(seq_some _ _ _ _ _ E)as[E1|(m & E1 & E2)].
- (* n=0: three stores and return *)
apply returned_if_yes in E1.
destruct(seq_some _ _ _ _ _ E1)as[Es|(m1 & Es & E1')];
[destruct(ev_store 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M1 & _ & G1 & _).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(seq_some _ _ _ _ _ E1')as[Es2|(m2 & Es2 & E2')];
[destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & _ & G2 & _).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(seq_some _ _ _ _ _ E2')as[Es3|(m3 & Es3 & E3')];
[destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & _ & _ & _).
destruct(return_mem _ _ _ _ E3')as(Mt & _);rewrite Mt,M3,M2,M1;reflexivity.
- destruct(ifskip_none _ _ _ _ E1)as(g1 & _ & [(_ & Ex)|(_ & ->)]).
{ exfalso;destruct(seq_none _ _ _ _ Ex)as(x1 & _ & Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2 & _ & Ex2);
destruct(seq_none _ _ _ _ Ex2)as(x3 & _ & Ex3);destruct(return_mem _ _ _ _ Ex3)as(_ & N);exact(N eq_refl). }
destruct(returned_decl _ _ _ _ _ _ _ E2)as(cv & u1 & Ecv & E3 & ->).
pose proof(ev_load _ ev 216 _ cp Ev Ecv R216)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(dv & u2 & Edv & E4 & ->).
assert(Ev1:FLOOKUP(globals(set_var(strlit "cap")(ValWord cp)s))(strlit "ev")=Some(ValWord ev))by exact Ev.
pose proof(ev_load _ ev 144 _ rd Ev1 Edv R144)as ->.
cbn[memory set_locals].
set(x2:=set_var(strlit "dst")(ValWord rd)(set_var(strlit "cap")(ValWord cp)s))in E4.
assert(Ln2:FLOOKUP(locals x2)(strlit "n")=Some(ValWord nv))by(unfold x2;rewrite !setv_other by discriminate;exact Ln).
assert(Lc2:FLOOKUP(locals x2)(strlit "cap")=Some(ValWord cp))by(unfold x2;rewrite setv_other by discriminate;exact(setv_here _ _ _)).
assert(Ld2:FLOOKUP(locals x2)(strlit "dst")=Some(ValWord rd))by exact(setv_here _ _ _).
assert(Ev2:FLOOKUP(globals x2)(strlit "ev")=Some(ValWord ev))by exact Ev.
assert(C2:code x2=guest_table)by exact C.
assert(Hp2:FLOOKUP(globals x2)(strlit "heap_ptr")=Some(ValWord hp))by exact Hp.
eapply returning_sequence in E4;[|vm_compute;reflexivity];destruct E4 as(w & E5 & E6).
assert(Inv:memory w a=memory s a /\code w=guest_table /\FLOOKUP(globals w)(strlit "ev")=Some(ValWord ev) /\
FLOOKUP(locals w)(strlit "n")=Some(ValWord nv) /\exists d,FLOOKUP(locals w)(strlit "dst")=Some(ValWord d) /\w2n d+w2n nv<=w2n rec).
{ destruct(ifskip_none _ _ _ _ E5)as(g2 & G2 & [(Nz2 & Et)|(Z2 & ->)]);rewrite(cmp_eval _ _ _ _ cp nv Lc2 Ln2)in G2;injection G2 as G2.
- destruct(seq_none _ _ _ _ Et)as(m1 & Eac & Est).
destruct(acall_none _ _ _ _ _ Eac)as(ba & lsa & rta & va & za & Ena & Eba & ->).
assert(Ar:extra.OPT_MMAP(eval x2)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some[ValWord(nv+n2w 8)%w]).
{ cbn[extra.OPT_MMAP eval];rewrite Ln2;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity. }
destruct(alloc_dest x2 za _ ba lsa rta(nv+n2w 8)%w va C2 Ena Ar(ex_intro _ hp(conj Hp2 Hpl))Eba)as(pp & -> & Bd).
assert(Dal:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)))by(vm_compute;reflexivity).
destruct(entry_locals x2 _ _ ba lsa rta _ _ _ _ C2 Dal Ena Ar)as(-> & ->).
lazymatch type of Eba with evaluate(_,?en)=_=>
destruct(heap_alloc_return en za(nv+n2w 8)%w(ValWord pp)(C2:code en=guest_table)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Eba)
as(hq & _ & _ & _ & _ & Mza & Gza) end.
rewrite wadd in Bd by(change(w2n(n2w 8:word 64))with 8;lia);change(w2n(n2w 8:word 64))with 8 in Bd.
set(m1:=set_var(strlit "dst")(ValWord pp)(set_locals(locals x2)za))in Est.
assert(Lm1:FLOOKUP(locals m1)(strlit "n")=Some(ValWord nv))by(unfold m1;rewrite setv_other by discriminate;exact Ln2).
assert(Ldm:FLOOKUP(locals m1)(strlit "dst")=Some(ValWord pp))by exact(setv_here _ _ _).
assert(Evm:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(unfold m1;cbn[globals set_var set_locals];rewrite Gza;exact Ev2).
assert(Mm1:memory m1=memory x2)by(unfold m1;cbn[memory set_var set_locals];exact Mza).
assert(Cm1:code m1=guest_table)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eba);exact C2).
destruct(seq_none _ _ _ _ Est)as(m2 & Es1 & Es2).
destruct(ev_store 144 _ _ _ _ _ a Es1 Evm(vw_local _ _ _ Ldm)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & L2 & G2' & C2').
assert(Evm2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2';exact Evm).
destruct(ev_store 216 _ _ _ _ _ a Es2 Evm2(vw_local _ _ _ ltac:(rewrite L2;exact Lm1))ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & L3 & G3 & C3).
split;[rewrite M3,M2,Mm1;reflexivity|].
split;[rewrite C3,C2';exact Cm1|].
split;[rewrite G3;exact Evm2|].
split;[rewrite L3,L2;exact Lm1|].
exists pp;split;[rewrite L3,L2;exact Ldm|change scratchStart with 2952790016 in *;lia].
- pose proof(cmp_false asm.Lower cp nv g2 G2 Z2)as Fq;cbn[asm.word_cmp]in Fq.
assert(Le:w2n nv<=w2n cp).
{ destruct(N.le_gt_cases(w2n nv)(w2n cp))as[L|Lt];[exact L|apply(proj2(WORD_LO cp nv))in Lt;rewrite Lt in Fq;discriminate Fq]. }
split;[reflexivity|split;[exact C2|split;[exact Ev2|split;[exact Ln2|exists rd;split;[exact Ld2|lia]]]]]. }
destruct Inv as(Mw & Cw & Evw & Lnw & d & Ldw & Bdw).
eapply returning_sequence in E6;[|vm_compute;reflexivity];destruct E6 as(w2 & Em & E7).
destruct(call_none _ _ _ _ Em)as(bm & lsm & rtm & vm & zm & Enm & Ebm & ->).
assert(Av:memcpy_avoids w[Var Local(strlit "dst");Var Local(strlit "p");Var Local(strlit "n")]a).
{ intros d0 s0 n0 A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1 & _ & A3).
cbn[eval]in A1,A3;rewrite Ldw in A1;rewrite Lnw in A3;injection A1 as <-;injection A3 as <-.
rewrite Dw in *;split;[lia|split;[lia|right;lia]]. }
pose proof(mc_keep w zm _ bm lsm rtm _ a Cw Enm Av Ebm)as Mz.
set(w2:=set_locals(locals w)zm)in E7.
assert(Pk:preserves_key(strlit "ev")7(strlit "memcpy")=true)by(vm_compute;reflexivity).
assert(Evw2:FLOOKUP(globals w2)(strlit "ev")=Some(ValWord ev)).
{ unfold w2;cbn[globals set_locals].
pose proof Enm as(vsm & _ & Lkm & _);rewrite Cw in Lkm.
rewrite(preserves_key_sound(strlit "ev")7(strlit "memcpy")Pk vsm _ _ _ Lkm(set_locals lsm(dec_clock w))zm _ Cw Ebm);exact Evw. }
assert(Lnw2:FLOOKUP(locals w2)(strlit "n")=Some(ValWord nv))by(unfold w2;cbn[locals set_locals];exact Lnw).
destruct(seq_some _ _ _ _ _ E7)as[Es|(m4 & Es & Er)];
[destruct(ev_store 152 _ _ _ _ _ a Es Evw2(vw_local _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es Evw2(vw_local _ _ _ Lnw2)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M4 & _).
destruct(return_mem _ _ _ _ Er)as(Mt & _);rewrite Mt,M4;unfold w2;cbn[memory set_locals];rewrite Mz;exact Mw.
Qed.
(* set_retdata(_,0): only the three ev-slot stores run. *)
Theorem set_retdata_zero_hkeep {F}(s t:state 64 F)(ev ew:word 64) ret:code s=guest_table ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(locals s)(strlit "n")=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->frame_record ev ->
evaluate(function_body guestFn_set_retdata,s)=(Some(panSem.Return ret),t) ->forall a,hcell ev a ->memory t a=memory s a.
Proof.
intros C Ev Ln Emp Fr E a Ha.
unfold function_body in E;cbn[guestFn_set_retdata body]in E.
destruct(seq_some _ _ _ _ _ E)as[E1|(m & E1 & E2)].
- apply returned_if_yes in E1.
destruct(seq_some _ _ _ _ _ E1)as[Es|(m1 & Es & E1')];
[destruct(ev_store 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 144 _ _ _ _ _ a Es Ev(vw_global _ _ _ Emp)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M1 & _ & G1 & _).
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite G1;exact Ev).
destruct(seq_some _ _ _ _ _ E1')as[Es2|(m2 & Es2 & E2')];
[destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 152 _ _ _ _ _ a Es2 Ev1(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M2 & _ & G2 & _).
assert(Ev2:FLOOKUP(globals m2)(strlit "ev")=Some(ValWord ev))by(rewrite G2;exact Ev1).
destruct(seq_some _ _ _ _ _ E2')as[Es3|(m3 & Es3 & E3')];
[destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as[[Q|Q]_];discriminate Q|].
destruct(ev_store 216 _ _ _ _ _ a Es3 Ev2(vw_const _ _)ltac:(lia)ltac:(lia)Fr Ha)as(_ & M3 & _ & _ & _).
destruct(return_mem _ _ _ _ E3')as(Mt & _);rewrite Mt,M3,M2,M1;reflexivity.
- exfalso;destruct(ifskip_none _ _ _ _ E1)as(g1 & G1 & [(_ & Ex)|(Z & _)]).
+ destruct(seq_none _ _ _ _ Ex)as(x1 & _ & Ex1);destruct(seq_none _ _ _ _ Ex1)as(x2 & _ & Ex2);
destruct(seq_none _ _ _ _ Ex2)as(x3 & _ & Ex3);destruct(return_mem _ _ _ _ Ex3)as(_ & N);exact(N eq_refl).
+ cbn[eval]in G1;rewrite Ln in G1;vm_compute in G1;injection G1 as <-;vm_compute in Z;discriminate Z.
Qed.
End Qz123d.

Module Qz123e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* keccak256 call contract over the evaluated length (position 1) and out (position 2). *)


(* Roots whose keccak256 out is a tracked alloc(32) block. *)


(* A constant length at every keccak256 site of the root discharges the length premise. *)
Lemma kc_const_len {F} root(e u:state 64 F) q args c:map(fun a=>nth_error a 1)(allcalls(strlit "keccak256")root)=[Some(Const(n2w c))] ->
c+136<dimword 64 ->lreach root e q u ->calls_here q(strlit "keccak256")args ->
forall vs n,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 1=Some(ValWord n) ->w2n n+136<dimword 64.
Proof.
intros M Fit R Here vs n Av N1.
pose proof(site_arg _ _ e u q args 1 _ vs _ R Here M Av N1)as E1;cbn[eval]in E1;injection E1 as <-.
rewrite w2n_n2w,N.mod_small;lia.
Qed.


(* mpt_nibble_key hashes into the static mpt_hash_scratch buffer. *)


(* Offset variant of the constant alloc tracker: out = x or x+c with x+(c+32) inside the block. *)
Section OTracker.
Variable tgt:funname.
Variable pos:nat.
Definition ob_site(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=tgt) then match nth_error args pos with
| Some(Var Local x)=>cmem x 32 env
| Some(Op asm.Add[Var Local x;Const c])=>cmem x(w2n c+32)env
| _=>false end else true.
Fixpoint ob(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>ob env a && ob(ck(fun k=>keeps_local k a)env)b
| If _ a b=>ob env a && ob env b
| While _ b=>ob(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>ob(ck(neqv y)env)b
| DecCall y _ f args b=>ob_site env f args && ob(cbdc y f args env)b
| panLang.Call o f args=>ob_site env f args && match o with Some(_,Some(_,(key,h)))=>ob(ck(neqv key)env)h |_=>true end
| _=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.






End OTracker.


(* compute_create2_contract_address: both keccak256 runs (into buf+53 and into h) keep every protected frame cell. *)
End Qz123e.

Module Qz123f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d Qz123e.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Sized constant-alloc tracker: at every tgt site the destination (dpos) is a local x and the size (spos) a constant c,
   with x tracked as an alloc block of at least c bytes. *)
Section QTracker.
Variable tgt:funname.
Variables dpos spos:nat.
Definition qb_site(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=
if bool_decide(f=tgt) then match nth_error args dpos,nth_error args spos with
| Some(Var Local x),Some(Const c)=>cmem x(w2n c)env |_,_=>false end else true.
Fixpoint qb(env:list(varname*N))(p:prog 64):bool:=match p with
| Seq a b=>qb env a && qb(ck(fun k=>keeps_local k a)env)b
| If _ a b=>qb env a && qb env b
| While _ b=>qb(ck(fun k=>keeps_local k b)env)b
| Dec y _ _ b=>qb(ck(neqv y)env)b
| DecCall y _ f args b=>qb_site env f args && qb(cbdc y f args env)b
| panLang.Call o f args=>qb_site env f args && match o with Some(_,Some(_,(key,h)))=>qb(ck(neqv key)env)h |_=>true end
| _=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.






End QTracker.
(* memzero call contract over its evaluated dst (position 0) and size (position 1). *)




(* Root contracts: buffer_read / memzero into a constant alloc block at least as large as the constant size
   (pre_ecrecover, pre_alt_bn128_add/mul buffer_read; pre_ecrecover, pre_ripemd160, pre_alt_bn128_pairing_check,
   pre_p256verify memzero of out). *)
End Qz123f.

Module Qz1240.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Every normally-ending statement run keeps each bound local bound with the same shape. *)
Definition SP {F}(s t:state 64 F):=forall key v,FLOOKUP(locals s)key=Some v ->exists w,FLOOKUP(locals t)key=Some w /\shape_of w=shape_of v.
Lemma SP_refl {F}(s:state 64 F):SP s s.
Proof. intros k v L;exists v;auto. Qed.
Lemma SP_trans {F}(s t u:state 64 F):SP s t ->SP t u ->SP s u.
Proof. intros A B k v L;destruct(A k v L)as(w & Lw & Sw);destruct(B k w Lw)as(w' & Lw' & Sw');exists w';split;[exact Lw'|congruence]. Qed.
Lemma SP_set {F}(s:state 64 F) x v:(forall w,FLOOKUP(locals s)x=Some w ->shape_of v=shape_of w) ->SP s(set_var x v s).
Proof.
intros H k w L;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=k))as[<-|N];[exists v;split;[reflexivity|exact(H w L)]|exists w;auto].
Qed.
Lemma SP_valid {F}(s:state 64 F) x v:is_valid_value s Local x v=true ->SP s(set_var x v s).
Proof. intro V;apply SP_set;intros w L;destruct(valid_local s x v V)as(w' & L' & S);rewrite L in L';injection L' as <-;exact S. Qed.
Lemma SP_locals {F}(s t:state 64 F):locals t=locals s ->SP s t.
Proof. intros E k v L;exists v;rewrite E;auto. Qed.
(* Scoped declaration: the inner run starts from set_var x val s and the result restores x. *)
Lemma SP_restore {F}(s u:state 64 F) x val:SP(set_var x val s)u ->SP s(set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u).
Proof.
intros H k v L;cbn[set_locals locals];rewrite res_var_lookup;destruct(decide(x=k))as[<-|N];[exists v;auto|].
apply H;rewrite set_var_key by exact N;exact L.
Qed.
Lemma SP_call {F}(s z:state 64 F):SP s(set_locals(locals s)z).
Proof. apply SP_locals;reflexivity. Qed.
Theorem run_keeps_shapes {F}(x:prog 64*state 64 F):forall r t,evaluate x=(r,t) ->normal_end r ->SP(snd x)t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros r t E N.
assert(Desc:forall q u,child_run p st q u ->forall rr v,evaluate(q,u)=(rr,v) ->normal_end rr ->SP u v).
{ intros q u Step rr v Ev Nv;exact(IH(q,u)(child_decreases _ _ _ _ Step)rr v Ev Nv). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D]].
- (* Dec *) destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
apply SP_restore with(val:=val);exact(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ B N).
- (* Assign *) destruct(eval st e);[|injection E as <- <-;apply SP_refl].
destruct(is_valid_value _ _ _ _)eqn:Vv;injection E as <- <-;[|apply SP_refl].
destruct vk;[exact(SP_valid _ _ _ Vv)|apply SP_locals;reflexivity].
- (* Primitive *) destruct(extra.OPT_MMAP _ _);[|injection E as <- <-;apply SP_refl];destruct(pan_primop _ _);[|injection E as <- <-;apply SP_refl].
destruct(is_valid_value _ _ _ _)eqn:Vv;injection E as <- <-;[exact(SP_valid _ _ _ Vv)|apply SP_refl].
- (* Seq *) destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as <- <-;exact(Desc _ _(seq_left_run p1 p2 st)_ _ L N).
+ exact(SP_trans _ _ _(Desc _ _(seq_left_run p1 p2 st)_ _ L(or_introl eq_refl))(Desc _ _(seq_right_run _ _ _ _ L)_ _ E N)).
- (* If *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;apply SP_refl].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);exact(Desc _ _ Step _ _ E N).
- (* While *) destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;apply SP_refl].
destruct(negb _)eqn:Z;[|injection E as <- <-;apply SP_refl].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C].
assert(Dc:SP st(dec_clock st))by(apply SP_locals;reflexivity).
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[res|].
+ destruct res;
try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D];
try solve[injection E as <- <-;exact(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_intror(or_introl eq_refl))))];
try solve[exact(SP_trans _ _ _(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_intror(or_intror eq_refl))))
(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))_ _ E N))].
+ exact(SP_trans _ _ _(SP_trans _ _ _ Dc(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ B(or_introl eq_refl)))
(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))_ _ E N)).
- (* Call *) destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;apply SP_refl].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as <- <-;apply SP_refl].
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
+ destruct(negb _)in E;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|].
destruct o as[[[[k name]|]handler]|];try solve[injection E as <- <-;first[apply SP_call|destruct N as[D|[D|D]];discriminate D]].
destruct(is_valid_value _ _ _ _)eqn:Valid in E;injection E as <- <-;[|destruct N as[D|[D|D]];discriminate D].
destruct k;[|apply SP_call].
apply SP_trans with(t:=set_locals(locals st)u);[apply SP_call|].
apply SP_set;intros w Lw;destruct(valid_local st name val Valid)as(w' & L' & S');cbn[locals set_locals]in Lw;rewrite L' in Lw;injection Lw as <-;exact S'.
+ destruct o as[[dst[[label[binding body]]|]]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Ok in E;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
apply Bool.andb_true_iff in Ok as[T V].
refine(SP_trans _ _ _ _(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh(proj1(bool_decide_spec _)T)V)_ _ E N)).
apply SP_trans with(t:=set_locals(locals st)u);[apply SP_call|].
apply SP_set;intros w Lw;destruct(valid_local st binding exn V)as(w' & L' & S');cbn[locals set_locals]in Lw;rewrite L' in Lw;injection Lw as <-;exact S'.
- (* DecCall *) destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as <- <-;apply SP_refl].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as <- <-;apply SP_refl].
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Shp;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as <- <-.
pose proof(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)_ _ Tail N)as Dt.
apply SP_restore with(val:=val);refine(SP_trans _ _ _(SP_locals _ _ eq_refl)Dt).
- (* ShMemLoad *) destruct vk.
+ destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- <-;apply SP_refl].
destruct(lookup_kvar Local x st)as[[[old]| | ]|]eqn:Lo;try solve[injection E as <- <-;apply SP_refl].
unfold sh_mem_load in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;
injection E as <- <-;first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D|
(apply SP_set;intros w0 Lw;unfold lookup_kvar in Lo;rewrite Lw in Lo;injection Lo as ->;reflexivity)|
(eapply SP_trans;[apply SP_set;intros w0 Lw;unfold lookup_kvar in Lo;rewrite Lw in Lo;injection Lo as ->;reflexivity|apply SP_locals;reflexivity])].
+ repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);
repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D].
- unfold sh_mem_store in E;repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as <- <-;
first[apply SP_refl|apply SP_locals;reflexivity|destruct N as[D|[D|D]];discriminate D].
Qed.
End Qz1240.

Module Qz1241.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz2b7 Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100a Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* R2 core: loop-indexed destinations x+i*k with an unsigned constant loop guard i<+b. *)
Lemma guard_lower {F}(s:state 64 F) i(b iv g:word 64):FLOOKUP(locals s)i=Some(ValWord iv) ->
eval s(Cmp asm.Lower(Var Local i)(Const b))=Some(ValWord g) ->g<>n2w 0 ->w2n iv<w2n b.
Proof.
intros Li G Nz;cbn[eval]in G;rewrite Li in G;injection G as G;cbn[asm.word_cmp]in G.
destruct(word_lo iv b)eqn:Lo;[exact(proj1(WORD_LO iv b)Lo)|subst g;contradiction Nz;reflexivity].
Qed.
Lemma mul_word_eval {F}(s:state 64 F) i(iv k:word 64):FLOOKUP(locals s)i=Some(ValWord iv) ->
eval s(Panop Mul[Var Local i;Const k])=Some(ValWord(iv*k)%w) /\eval s(Panop Mul[Const k;Var Local i])=Some(ValWord(k*iv)%w).
Proof. intro L;split;cbn[eval extra.OPT_MMAP];rewrite L;reflexivity. Qed.
Lemma wmul_small(a k:word 64):w2n a*w2n k<dimword 64 ->w2n(a*k)%w=w2n a*w2n k.
Proof. intro H;unfold word_mul;rewrite w2n_n2w;apply N.mod_small;exact H. Qed.
(* The indexed destination ends within the room of x when i<b and the room covers b strides of k (n<=k). *)
Theorem idx_dest {F}(s:state 64 F) x i(p iv k a:word 64) b n H:H<dimword 64 ->
FLOOKUP(locals s)x=Some(ValWord p) ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b ->n<=w2n k ->w2n p+b*w2n k<=H ->
(eval s(Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]])=Some(ValWord a) \/
eval s(Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]])=Some(ValWord a)) ->w2n a+n<=H.
Proof.
intros Hd Lx Li Lt Ln Room E;destruct(mul_word_eval s i iv k Li)as(M1 & M2).
assert(Mk:w2n iv*w2n k<dimword 64)by nia.
destruct E as[E|E];destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->;
cbn[eval]in A1;rewrite Lx in A1;injection A1 as <-;[rewrite M1 in B1|rewrite M2 in B1];injection B1 as <-.
- rewrite wadd by(rewrite wmul_small by exact Mk;nia);rewrite wmul_small by exact Mk;nia.
- rewrite(WORD_MULT_COMM k iv).
rewrite wadd by(rewrite wmul_small by exact Mk;nia);rewrite wmul_small by exact Mk;nia.
Qed.
(* RawRes form for an indexed store whose stored value has at most k/8 words. *)
End Qz1241.

Module Qz1242.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1241.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* ---------- Reflected pointer-provenance checker: expression level ---------- *)
Definition renv:=list(varname*N).
Definition senv:=list(varname*shape).
Definition okH {F}(H:N)(env:renv)(s:state 64 F):=forall x c p,In(x,c)env ->FLOOKUP(locals s)x=Some(ValWord p) ->w2n p+c<=H.
Fixpoint sget(se:senv)(x:varname):option shape:=match se with []=>None |(y,sh)::r=>if bool_decide(y=x) then Some sh else sget r x end.
Definition sok {F}(se:senv)(s:state 64 F):=forall x sh,sget se x=Some sh ->exists v,FLOOKUP(locals s)x=Some v /\shape_of v=sh.
Fixpoint aget(env:renv)(x:varname):option N:=match env with []=>None |(y,c)::r=>if bool_decide(y=x) then Some c else aget r x end.
Lemma aget_in env x c:aget env x=Some c ->In(x,c)env.
Proof. induction env as[|[y d]r IH];cbn;[discriminate|];destruct(bool_decide(y=x))eqn:B;[apply bool_decide_spec in B;subst;intro E;injection E as ->;left;reflexivity|intro E;right;exact(IH E)]. Qed.
(* Constant folding of sizes. *)
Fixpoint cval(e:exp 64):option(word 64):=match e with
| Const w=>Some w
| Op asm.Add[a;b]=>match cval a,cval b with Some x,Some y=>Some(x+y)%w |_,_=>None end
| Panop Mul[a;b]=>match cval a,cval b with Some x,Some y=>Some(x*y)%w |_,_=>None end
| _=>None end.
Lemma cval_sound {F}(s:state 64 F):forall e w,cval e=Some w ->eval s e=Some(ValWord w).
Proof.
fix IH 1;intros e w0 Cv;destruct e as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[cval]in Cv;try discriminate Cv.
- injection Cv as <-;reflexivity.
- destruct bop;try discriminate Cv;destruct l as[|a[|b[|c rest]]];try discriminate Cv.
destruct(cval a)as[x|]eqn:Ca;[|discriminate Cv];destruct(cval b)as[y|]eqn:Cb;[|discriminate Cv];injection Cv as <-.
cbn[eval extra.OPT_MMAP];rewrite(IH a x Ca),(IH b y Cb);cbn;rewrite(proj1 WORD_ADD_0);reflexivity.
- destruct pop;try discriminate Cv;destruct l as[|a[|b[|c rest]]];try discriminate Cv.
destruct(cval a)as[x|]eqn:Ca;[|discriminate Cv];destruct(cval b)as[y|]eqn:Cb;[|discriminate Cv];injection Cv as <-.
cbn[eval extra.OPT_MMAP];rewrite(IH a x Ca),(IH b y Cb);reflexivity.
Qed.
Fixpoint pform(e:exp 64):option(varname*N):=match e with
| Var Local x=>Some(x,0)
| Op asm.Add[e1;e2]=>match pform e1,cval e2 with Some(x,c),Some w=>Some(x,c+w2n w) |_,_=>None end
| Op asm.Add[e1;e2;e3]=>match pform e1,cval e2,cval e3 with Some(x,c),Some w,Some w'=>Some(x,c+w2n w+w2n w') |_,_,_=>None end
| _=>None end.
Lemma pform_sound {F}(s:state 64 F):forall e x c a,pform e=Some(x,c) ->eval s e=Some(ValWord a) ->
exists p,FLOOKUP(locals s)x=Some(ValWord p) /\(w2n p+c<dimword 64 ->w2n a=w2n p+c).
Proof.
fix IH 1;intros e x c a P E;destruct e as[c0|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[pform]in P;try discriminate P.
- destruct vk;try discriminate P;injection P as <- <-;cbn[eval]in E;exists a;split;[exact E|lia].
- destruct bop;try discriminate P;destruct l as[|e1[|e2[|e3[|e4 rest]]]];try discriminate P.
2:{ destruct(pform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];
destruct(cval e3)as[w'|]eqn:C3;[|discriminate P];injection P as <- <-.
cbn[eval extra.OPT_MMAP]in E;rewrite(cval_sound s e2 w C2),(cval_sound s e3 w' C3)in E.
destruct(eval s e1)as[[[a1]| |]|]eqn:A1;cbn in E;try discriminate E;injection E as <-.
destruct(IH e1 x1 c1 a1 P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite(proj1 WORD_ADD_0).
assert(Ww:w2n(w+w')%w=w2n w+w2n w')by(apply wadd;lia).
rewrite wadd by(rewrite Wa,Ww by lia;lia);rewrite Wa,Ww by lia;lia. }
destruct(pform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];injection P as <- <-.
destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->.
rewrite(cval_sound s e2 w C2)in B1;injection B1 as <-.
destruct(IH e1 x1 c1 aa P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite wadd by(rewrite Wa by lia;lia);rewrite Wa by lia;lia.
Qed.
Definition ptr_ok(env:renv)(e:exp 64)(n:N):bool:=match pform e with Some(x,c)=>cmem x(c+n)env |None=>false end.
Lemma cmem_in x n env:cmem x n env=true ->exists c,In(x,c)env /\n<=c.
Proof.
unfold cmem;intro Q;apply existsb_exists in Q as([x' c'] & I & Q);apply andb_true_iff in Q as(Q1 & Q2);
apply bool_decide_spec in Q1;apply N.leb_le in Q2;cbn in Q1,Q2;subst x';exists c';auto.
Qed.
Lemma ptr_sound {F} H env(s:state 64 F) e n a:H<dimword 64 ->okH H env s ->ptr_ok env e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O P E;unfold ptr_ok in P;destruct(pform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(cmem_in _ _ _ P)as(r & I & Le);destruct(pform_sound s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;rewrite Wa by lia;lia.
Qed.
(* ---------- R3 core: static (global-based) destinations ---------- *)
Fixpoint gform(e:exp 64):option(varname*N):=match e with
| Var Global g=>Some(g,0)
| Op asm.Add[e1;e2]=>match gform e1,cval e2 with Some(x,c),Some w=>Some(x,c+w2n w) |_,_=>None end
| Op asm.Add[e1;e2;e3]=>match gform e1,cval e2,cval e3 with Some(x,c),Some w,Some w'=>Some(x,c+w2n w+w2n w') |_,_,_=>None end
| _=>None end.
Lemma gform_sound {F}(s:state 64 F):forall e x c a,gform e=Some(x,c) ->eval s e=Some(ValWord a) ->
exists p,FLOOKUP(globals s)x=Some(ValWord p) /\(w2n p+c<dimword 64 ->w2n a=w2n p+c).
Proof.
fix IH 1;intros e x c a P E;destruct e as[c0|vk y|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[gform]in P;try discriminate P.
- destruct vk;try discriminate P;injection P as <- <-;cbn[eval]in E;exists a;split;[exact E|lia].
- destruct bop;try discriminate P;destruct l as[|e1[|e2[|e3[|e4 rest]]]];try discriminate P.
2:{ destruct(gform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];
destruct(cval e3)as[w'|]eqn:C3;[|discriminate P];injection P as <- <-.
cbn[eval extra.OPT_MMAP]in E;rewrite(cval_sound s e2 w C2),(cval_sound s e3 w' C3)in E.
destruct(eval s e1)as[[[a1]| |]|]eqn:A1;cbn in E;try discriminate E;injection E as <-.
destruct(IH e1 x1 c1 a1 P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite(proj1 WORD_ADD_0).
assert(Ww:w2n(w+w')%w=w2n w+w2n w')by(apply wadd;lia).
rewrite wadd by(rewrite Wa,Ww by lia;lia);rewrite Wa,Ww by lia;lia. }
destruct(gform e1)as[[x1 c1]|]eqn:P1;[|discriminate P];destruct(cval e2)as[w|]eqn:C2;[|discriminate P];injection P as <- <-.
destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & Ed);injection Ed as ->.
rewrite(cval_sound s e2 w C2)in B1;injection B1 as <-.
destruct(IH e1 x1 c1 aa P1 A1)as(p & Lp & Wa);exists p;split;[exact Lp|].
intro Lt;rewrite wadd by(rewrite Wa by lia;lia);rewrite Wa by lia;lia.
Qed.
(* Static-table rule: global g holds an address with room c below H. *)
Definition okG {F}(H:N)(stat:renv)(s:state 64 F):=forall g c p,In(g,c)stat ->FLOOKUP(globals s)g=Some(ValWord p) ->w2n p+c<=H.
Definition gptr_ok(stat:renv)(e:exp 64)(n:N):bool:=match gform e with Some(g,c)=>cmem g(c+n)stat |None=>false end.
Lemma gptr_sound {F} H stat(s:state 64 F) e n a:H<dimword 64 ->okG H stat s ->gptr_ok stat e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O P E;unfold gptr_ok in P;destruct(gform e)as[[x c]|]eqn:Pf;[|discriminate P].
destruct(cmem_in _ _ _ P)as(r & I & Le);destruct(gform_sound s e x c a Pf E)as(p & Lp & Wa).
pose proof(O _ _ _ I Lp)as Bd;rewrite Wa by lia;lia.
Qed.
(* Static size (in words) of a stored value. *)
Definition is_const(e:exp 64):bool:=match e with Const _=>true |_=>false end.
Definition vsize(se:senv)(e:exp 64):option N:=match e with
| Const _=>Some 1
| Var Local x=>match sget se x with Some sh=>if is_wf_shape_nil sh then Some(size_of_shape sh) else None |None=>None end
| panLang.RStruct es=>if forallb is_const es then Some(N.of_nat(length es)) else None
| panLang.Load sh _=>if is_wf_shape_nil sh then Some(size_of_shape sh) else None
| Op _ _|Panop _ _|Cmp _ _ _|Shift _ _ _|LoadByte _|Load32 _=>Some 1
| _=>None end.
Lemma consts_flatten {F}(s:state 64 F) es vs:forallb is_const es=true ->extra.OPT_MMAP(eval s)es=Some vs ->LENGTH(FLAT(MAP flatten vs))=N.of_nat(length es).
Proof.
revert vs;induction es as[|e0 es IH];intros vs A M;cbn[extra.OPT_MMAP]in M.
- injection M as <-;reflexivity.
- cbn[forallb]in A;apply andb_true_iff in A as(A0 & A1);destruct e0;try discriminate A0.
cbn[eval]in M;destruct(extra.OPT_MMAP(eval s)es)as[vs'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
pose proof(IH vs' A1 eq_refl)as I;simpl;rewrite I;lia.
Qed.
Lemma vsize_sound {F} se(s:state 64 F) e vv n:sok se s ->eval s e=Some vv ->vsize se e=Some n ->LENGTH(flatten vv)=n.
Proof.
intros So E V;destruct e as[c|vk x|es| | | |sh e1| | | | | | | | |];try discriminate V;
try solve[cbn[vsize]in V;injection V as <-;cbn[eval]in E;
repeat(match type of E with context[match ?zz with _=>_ end]=>destruct zz end);
try discriminate E;
repeat match type of E with option_map _ ?o=Some _=>destruct o;cbn in E;[|discriminate E] end;
injection E as <-;reflexivity].
- destruct vk;try discriminate V;cbn[vsize]in V.
destruct(sget se x)as[sh|]eqn:G;[|discriminate V];destruct(is_wf_shape_nil sh)eqn:Wf;[|discriminate V];injection V as <-.
destruct(So _ _ G)as(w & L & Sw);cbn[eval]in E;rewrite L in E;injection E as ->.
rewrite length_flatten_eq_size_of_shape by(rewrite Sw;exact Wf);rewrite Sw;reflexivity.
- cbn[vsize]in V;destruct(forallb is_const es)eqn:A;[injection V as <-|discriminate V].
cbn[eval]in E;destruct(extra.OPT_MMAP(eval s)es)as[vs|]eqn:M;[|discriminate E];injection E as <-.
cbn[flatten];exact(consts_flatten s es vs A M).
- cbn[vsize]in V;destruct(is_wf_shape_nil sh)eqn:Wf;[injection V as <-|discriminate V].
cbn[eval]in E;destruct(is_wf_shape _ _);[|discriminate E].
destruct(eval s e1)as[[[w]| |]|];try discriminate E.
pose proof(mem_load_some_shape_eq _ _ _ _ _ _ E)as Sh.
rewrite length_flatten_eq_size_of_shape by(rewrite Sh;exact Wf);rewrite Sh;reflexivity.
Qed.
Lemma misses_below(a dst:word 64) ws:w2n dst+8*LENGTH ws<=w2n a ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Le;cbn[misses_words];[exact I|].
cbn[LENGTH]in Le;pose proof(w2n_lt a)as La;change(dimword 64)with 18446744073709551616 in La.
split;[intro E;subst;lia|].
apply IH;change(byte.bytes_in_word:word 64)with(n2w 8:word 64);
rewrite wadd by(change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;lia);
change(w2n(n2w 8:word 64))with 8;lia.
Qed.
Definition cbdc2(y:varname)(f:funname)(args:list(exp 64))(env:renv):renv:=
let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc") then match args with [a]=>match cval a with Some w=>(y,w2n w)::e' |None=>e' end |_=>e' end else e'.
(* ---------- Reflected checker: statement level ---------- *)
Section Prov.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
(* Index facts: (i,b) means local i holds a word below b. *)
Definition okIx {F}(ix:renv)(s:state 64 F):=forall i b iv,In(i,b)ix ->FLOOKUP(locals s)i=Some(ValWord iv) ->w2n iv<b.
Lemma okIx_keep {F} ix pr(s u:state 64 F):okIx ix s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okIx(ck pr ix)u.
Proof. intros O K x c p I L;destruct(ck_sub pr ix x c I)as(I' & Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Definition ipat(e:exp 64):option(varname*varname*word 64*bool):=match e with
| Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]]=>Some(x,i,k,true)
| Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]]=>Some(x,i,k,false)
| _=>None end.
Lemma ipat_sound e x i k o:ipat e=Some(x,i,k,o) ->
e=(if o then Op asm.Add[Var Local x;Panop Mul[Var Local i;Const k]] else Op asm.Add[Var Local x;Panop Mul[Const k;Var Local i]]).
Proof.
unfold ipat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);
injection P as <- <- <- <-;reflexivity.
Qed.
Definition iptr_ok(env ix:renv)(e:exp 64)(n:N):bool:=match ipat e with
| Some(x,i,k,_)=>(n<=?w2n k) && existsb(fun ib=>bool_decide(fst ib=i) && cmem x(snd ib*w2n k)env)ix |None=>false end.
Definition ptr_ok2(env ix:renv)(e:exp 64)(n:N):bool:=ptr_ok env e n || iptr_ok env ix e n || gptr_ok stat e n.
Lemma ptr2_sound {F} H env ix(s:state 64 F) e n a:H<dimword 64 ->okH H env s ->okIx ix s ->okG H stat s ->ptr_ok2 env ix e n=true ->
eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O Oi Og P E;apply orb_true_iff in P as[P|P];[|exact(gptr_sound H stat s e n a Hd Og P E)].
apply orb_true_iff in P as[P|P];[exact(ptr_sound H env s e n a Hd O P E)|].
unfold iptr_ok in P;destruct(ipat e)as[[[[x i]k]o]|]eqn:Ip;[|discriminate P].
apply andb_true_iff in P as(Ln & Ex);apply N.leb_le in Ln.
apply existsb_exists in Ex as([i' bnd] & Ib & Q);apply andb_true_iff in Q as(Q1 & Q2);apply bool_decide_spec in Q1;cbn in Q1,Q2;subst i'.
destruct(cmem_in _ _ _ Q2)as(r & Ir & Le).
pose proof(ipat_sound e x i k o Ip)as ->.
assert(Lk:exists p iv,FLOOKUP(locals s)x=Some(ValWord p) /\FLOOKUP(locals s)i=Some(ValWord iv)).
{ destruct o;destruct(add_inputs _ _ _ _ E)as(aa & bb & A1 & B1 & _);cbn[eval]in A1;
cbn[eval extra.OPT_MMAP]in B1;destruct(FLOOKUP(locals s)i)as[[[iv]| |]|];cbn in B1;try discriminate B1;exists aa,iv;auto. }
destruct Lk as(p & iv & Lx & Li).
pose proof(O _ _ _ Ir Lx)as Rm;pose proof(Oi _ _ _ Ib Li)as Lt.
refine(idx_dest s x i p iv k a bnd n H Hd Lx Li Lt Ln ltac:(nia)_).
destruct o;[left|right];exact E.
Qed.
Definition gpat(g:exp 64):option(varname*word 64):=match g with Cmp asm.Lower(Var Local i)(Const c)=>Some(i,c) |_=>None end.
Lemma gpat_sound g i c:gpat g=Some(i,c) ->g=Cmp asm.Lower(Var Local i)(Const c).
Proof. unfold gpat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <-;reflexivity. Qed.
Definition ixadd(g:exp 64)(ix:renv):renv:=match gpat g with Some(i,c)=>(i,w2n c)::ix |None=>ix end.
Lemma ixadd_ok {F} g ix(s:state 64 F) w:okIx ix s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->okIx(ixadd g ix)s.
Proof.
intros O G Nz;unfold ixadd;destruct(gpat g)as[[i c]|]eqn:Gp;[|exact O].
pose proof(gpat_sound g i c Gp)as ->.
intros i' b iv[Eq|I] L;[injection Eq as <- <-;exact(guard_lower s i c iv w L G Nz)|exact(O _ _ _ I L)].
Qed.
Definition callok(env ix:renv)(f:funname)(args:list(exp 64)):bool:=
if isW f then match wreq f args with Some rs=>forallb(fun r=>ptr_ok2 env ix(fst r)(snd r))rs |None=>false end
else inS f && forallb(fun jr=>match nth_error args(fst jr)with Some e=>ptr_ok2 env ix e(snd jr) |None=>false end)(spec f).
Definition decenv(y:varname)(e:exp 64)(env:renv):renv:=let e':=ck(neqv y)env in
match pform e with Some(x,c)=>match aget env x with Some r=>if c<=?r then(y,r-c)::e' else e' |None=>e' end
|None=>match gform e with Some(g,c)=>match aget stat g with Some r=>if c<=?r then(y,r-c)::e' else e' |None=>e' end |None=>e' end end.
Definition srem(k:varname)(se:senv):senv:=filter(fun p=>negb(bool_decide(fst p=k)))se.
Fixpoint chk(se:senv)(env ix:renv)(p:prog 64):bool:=match p with
| Seq a b=>chk se env ix a && chk se(ck(fun k=>keeps_local k a)env)(ck(fun k=>keeps_local k a)ix)b
| If _ a b=>chk se env ix a && chk se env ix b
| While g b=>chk se(ck(fun k=>keeps_local k b)env)(ixadd g(ck(fun k=>keeps_local k b)ix))b
| Dec y sh e b=>chk((y,sh)::se)(decenv y e env)(ck(neqv y)ix)b
| DecCall y sh f args b=>callok env ix f args && chk((y,sh)::se)(cbdc2 y f args env)(ck(neqv y)ix)b
| panLang.Call o f args=>callok env ix f args && match o with Some(_,Some(_,(key,h)))=>chk(srem key se)(ck(neqv key)env)(ck(neqv key)ix)h |_=>true end
| panLang.Store de dv=>match ev_offset de with Some _=>true |None=>match vsize se dv with Some n=>ptr_ok2 env ix de(8*n) |None=>false end end
| StoreByte de _=>ptr_ok2 env ix de 1
| _=>true end.
Lemma okH_keep {F} H env pr(s u:state 64 F):okH H env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->okH H(ck pr env)u.
Proof. intros O K x c p I L;destruct(ck_sub pr env x c I)as(I' & Px);rewrite(K x Px)in L;exact(O x c p I' L). Qed.
Lemma sok_SP {F} se(s u:state 64 F):sok se s ->SP s u ->sok se u.
Proof. intros So Sp x sh G;destruct(So x sh G)as(v & L & Sv);destruct(Sp x v L)as(w & Lw & Sw);exists w;split;[exact Lw|congruence]. Qed.
Lemma sok_cons {F} se(s:state 64 F) y sh val:sok se s ->shape_of val=sh ->sok((y,sh)::se)(set_var y val s).
Proof.
intros So Sv x sh' G;cbn[sget]in G;destruct(bool_decide(y=x))eqn:B.
- apply bool_decide_spec in B;subst x;injection G as <-;exists val;split;[exact(setv_here _ _ _)|exact Sv].
- assert(N:y<>x)by(intro Q;rewrite(proj2(bool_decide_spec _)Q)in B;discriminate B).
destruct(So x sh' G)as(v & L & Sv');exists v;split;[rewrite setv_other by exact N;exact L|exact Sv'].
Qed.
Lemma sget_srem k se x:sget(srem k se)x=if bool_decide(k=x) then None else sget se x.
Proof.
unfold srem;induction se as[|[y sh]r IH];[cbn;destruct(bool_decide(k=x));reflexivity|].
cbn[filter fst];destruct(bool_decide(y=k))eqn:Byk;cbn[negb].
- apply bool_decide_spec in Byk;subst y;rewrite IH;destruct(bool_decide(k=x))eqn:B;[reflexivity|];cbn[sget];rewrite B;reflexivity.
- cbn[sget];destruct(bool_decide(y=x))eqn:Byx.
+ apply bool_decide_spec in Byx;subst y;destruct(bool_decide(k=x))eqn:B;[|reflexivity].
apply bool_decide_spec in B;subst k;rewrite bool_decide_eq_true_2 in Byk by reflexivity;discriminate Byk.
+ rewrite IH;reflexivity.
Qed.
Lemma sok_rem {F} se(s u:state 64 F) k:sok se s ->(forall x,x<>k ->FLOOKUP(locals u)x=FLOOKUP(locals s)x) ->sok(srem k se)u.
Proof.
intros So K x sh G;rewrite sget_srem in G;destruct(bool_decide(k=x))eqn:B;[discriminate G|].
assert(N:x<>k)by(intro Q;subst;rewrite bool_decide_eq_true_2 in B by reflexivity;discriminate B).
rewrite(K x N);exact(So x sh G).
Qed.
Lemma decenv_ok {F} H env(s:state 64 F) x e0 val:H<dimword 64 ->okH H env s ->okG H stat s ->eval s e0=Some val ->okH H(decenv x e0 env)(set_var x val s).
Proof.
intros Hd O Og Ev.
assert(Kp:okH H(ck(neqv x)env)(set_var x val s))by(apply(okH_keep H env _ s _ O);intros k K;apply set_var_key;exact(neqv_true x k K)).
unfold decenv;destruct(pform e0)as[[y c]|]eqn:Pf.
- destruct(aget env y)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
destruct(pform_sound s e0 y c p0 Pf Ev)as(p & Lp & Wa);pose proof(O _ _ _(aget_in _ _ _ Ag)Lp)as Bd.
rewrite Wa by lia;lia.
- destruct(gform e0)as[[g c]|]eqn:Gf;[|exact Kp];destruct(aget stat g)as[r|]eqn:Ag;[|exact Kp];destruct(c<=?r)eqn:Lr;[|exact Kp];apply N.leb_le in Lr.
intros z c' p0[Eq|I];[|exact(Kp z c' p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as ->.
destruct(gform_sound s e0 g c p0 Gf Ev)as(p & Lp & Wa);pose proof(Og _ _ _(aget_in _ _ _ Ag)Lp)as Bd.
rewrite Wa by lia;lia.
Qed.
Section Act.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Lemma chk_step se env ix p(s:state 64 F) q u:lreach b e p s ->chk se env ix p=true ->okH H env s ->okIx ix s ->sok se s ->lchild p s q u ->
exists se' env' ix',chk se' env' ix' q=true /\okH H env' u /\okIx ix' u /\sok se' u.
Proof.
intros At A O Oi So L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[chk]in A;repeat rewrite andb_true_iff in A.
- (* Dec *) exists((x,sh)::se),(decenv x e0 env),(ck(neqv x)ix);split;[exact A|split;[|split;[|exact(sok_cons se s x sh val So(eq_sym H1))]]].
+ exact(decenv_ok H env s x e0 val Hd O(HG _ _ At)H0).
+ apply(okIx_keep ix _ s _ Oi);intros k K;apply set_var_key;exact(neqv_true x k K).
- exists se,env,ix;split;[tauto|split;[|split];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[tauto|split;[|split]].
+ apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- exists se,env,ix;split;[destruct(negb _);tauto|split;[|split];assumption].
- exists se,(ck(fun k=>keeps_local k p)env),(ixadd g(ck(fun k=>keeps_local k p)ix));split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ exact(ixadd_ok g _ s w(okIx_keep ix _ s s Oi(fun k _=>eq_refl))H0 H1:okIx _(dec_clock s)).
+ intros x sh G;exact(So x sh G).
- exists se,(ck(fun k=>keeps_local k p)env),(ck(fun k=>keeps_local k p)ix);split;[cbn[chk];rewrite !ck_idem;exact A|].
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u)|- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
split;
[apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|split;[apply(okIx_keep ix _ s u Oi);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))]] end.
- destruct A as(_ & A);exists(srem key se),(ck(neqv key)env),(ck(neqv key)ix);split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- destruct A as(_ & A);exists((key,sh)::se),(cbdc2 key f args env),(ck(neqv key)ix);split;[exact A|split;[|split]].
3:{ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
lazymatch goal with Hs:shape_of val=sh |- _=>exact(sok_cons se _ key sh val So' Hs) end. }
2:{ apply(okIx_keep ix _ s _ Oi);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
assert(Keep:okH H(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc2;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc2;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct(cval a0)as[w|]eqn:Cw;[|exact Keep].
assert(Ar':extra.OPT_MMAP(eval s)[a0]=Some[ValWord w])by(cbn[extra.OPT_MMAP];rewrite(cval_sound s a0 w Cw);reflexivity).
lazymatch goal with En:entry_call s _ _ body ls rt,Ev:evaluate(body,_)=(Some(panSem.Return val),u)|- _=>
destruct(alloc_dest s u _ body ls rt w val Cs En Ar'(HA key sh _ q s At)Ev)as(pp & -> & Bd) end.
intros x0 c0 p0[Eq|I];[|exact(Keep x0 c0 p0 I)].
injection Eq as <- <-;rewrite setv_here;intro Q;injection Q as <-;lia.
Qed.
Theorem chk_sound se env ix q(u:state 64 F):chk se env ix b=true ->okH H env e ->okIx ix e ->sok se e ->lreach b e q u ->
exists se' env' ix',chk se' env' ix' q=true /\okH H env' u /\okIx ix' u /\sok se' u.
Proof.
intros A O Oi So R;induction R as[|p s q u R IH L];[exists se,env,ix;auto|].
destruct IH as(se' & env' & ix' & A' & O' & Oi' & S');exact(chk_step se' env' ix' p s q u R A' O' Oi' S' L).
Qed.
End Act.
(* Site consequences of a passing check. *)
Lemma store_site {F} H se env ix de dv(s:state 64 F) dst v:H<dimword 64 ->chk se env ix(panLang.Store de dv)=true ->ev_offset de=None ->okH H env s ->okIx ix s ->okG H stat s ->sok se s ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros Hd A K O Oi Og So D V;cbn[chk]in A;rewrite K in A;destruct(vsize se dv)as[n|]eqn:Vs;[|discriminate A].
rewrite(vsize_sound se s dv v n So V Vs);exact(ptr2_sound H env ix s de(8*n)dst Hd O Oi Og A D).
Qed.
Lemma byte_site {F} H se env ix de dv(s:state 64 F) dst:H<dimword 64 ->chk se env ix(StoreByte de dv)=true ->okH H env s ->okIx ix s ->okG H stat s ->
eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. intros Hd A O Oi Og D;cbn[chk]in A;exact(ptr2_sound H env ix s de 1 dst Hd O Oi Og A D). Qed.
Lemma callok_of se env ix q f args:chk se env ix q=true ->calls_here q f args ->callok env ix f args=true.
Proof. intros A Here;destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[chk]in A;apply andb_true_iff in A;tauto. Qed.
Lemma wcall_site {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok env ix f args=true ->isW f=true ->okH H env s ->okIx ix s ->okG H stat s ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;destruct(wreq f args)as[rs|];[|discriminate A].
exists rs;split;[reflexivity|];intros x n a I E;rewrite forallb_forall in A;exact(ptr2_sound H env ix s x n a Hd O Oi Og(A(x,n)I)E).
Qed.
Lemma scall_site {F} H env ix f args(s:state 64 F):H<dimword 64 ->callok env ix f args=true ->isW f=false ->okH H env s ->okIx ix s ->okG H stat s ->
inS f=true /\forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H.
Proof.
intros Hd A Wf O Oi Og;unfold callok in A;rewrite Wf in A;apply andb_true_iff in A as(Si & A);split;[exact Si|].
intros j r x a I N E;rewrite forallb_forall in A;pose proof(A(j,r)I)as P;cbn[fst snd]in P;rewrite N in P.
exact(ptr2_sound H env ix s x r a Hd O Oi Og P E).
Qed.
(* ---------- Inter-procedural level: explicit span contracts at call entries ---------- *)
Definition params(f:funname):list(varname*shape):=match FLOOKUP guest_table f with Some(ps,_)=>ps |None=>[] end.
Definition pname(f:funname)(j:nat):varname:=match nth_error(params f)j with Some(x,_)=>x |None=>strlit "" end.
Definition env0(f:funname):renv:=map(fun jr=>(pname f(fst jr),snd jr))(spec f).
Definition fcheck(f:funname):bool:=match FLOOKUP guest_table f with
| Some(ps,(bd,_))=>forallb(fun jr=>Nat.ltb(fst jr)(length ps))(spec f) && chk ps(env0 f)[] bd |None=>false end.
End Prov.
Lemma zip_notin(fm:fmap varname(v 64)) ks vs k:~In k ks ->FLOOKUP(fm |++ ZIP(ks,vs))k=FLOOKUP fm k.
Proof.
revert fm vs;induction ks as[|k0 ks IH];intros fm vs N;[reflexivity|];destruct vs as[|v0 vs];[reflexivity|].
change(FLOOKUP((fm |+ (k0,v0)) |++ ZIP(ks,vs))k=FLOOKUP fm k).
rewrite IH by(intro I;exact(N(or_intror I)));rewrite FLOOKUP_UPDATE;destruct(decide(k0=k))as[<-|_];[contradiction(N(or_introl eq_refl))|reflexivity].
Qed.
Lemma zip_nth(fm:fmap varname(v 64)) ks vs j k:NoDup ks ->length ks=length vs ->nth_error ks j=Some k ->FLOOKUP(fm |++ ZIP(ks,vs))k=nth_error vs j.
Proof.
revert fm vs j;induction ks as[|k0 ks IH];intros fm vs j Nd Ln Nj;[destruct j;discriminate Nj|].
destruct vs as[|v0 vs];[discriminate Ln|];cbn in Ln;injection Ln as Ln;inversion Nd as[|? ? Nin Nd'];subst.
change(FLOOKUP((fm |+ (k0,v0)) |++ ZIP(ks,vs))k=nth_error(v0::vs)j).
destruct j as[|j];cbn in Nj;cbn[nth_error].
- injection Nj as <-;rewrite zip_notin by exact Nin;rewrite FLOOKUP_UPDATE;destruct(decide(k0=k0))as[_|Q];[reflexivity|contradiction Q;reflexivity].
- exact(IH _ vs j Nd' Ln Nj).
Qed.
Lemma sget_nth se x sh:sget se x=Some sh ->exists j,nth_error se j=Some(x,sh).
Proof.
induction se as[|[y sh0]r IH];cbn[sget];[discriminate|];destruct(bool_decide(y=x))eqn:B.
- apply bool_decide_spec in B;subst;intro E;injection E as ->;exists O;reflexivity.
- intro G;destruct(IH G)as(j & Nj);exists(S j);exact Nj.
Qed.
Lemma rel_nth(ps:list(varname*shape))(vs:list(v 64)) j p v:LIST_REL(fun vshape arg=>snd vshape=shape_of arg)ps vs ->
nth_error ps j=Some p ->nth_error vs j=Some v ->snd p=shape_of v.
Proof.
intro R;revert j;induction R as[|p0 v0 ps0 vs0 Hd Tl IH];intros j Np Nv;[destruct j;discriminate Np|].
destruct j;cbn in Np,Nv;[injection Np as <-;injection Nv as <-;exact Hd|exact(IH j Np Nv)].
Qed.
Lemma rel_len(ps:list(varname*shape))(vs:list(v 64)):LIST_REL(fun vshape arg=>snd vshape=shape_of arg)ps vs ->length ps=length vs.
Proof. induction 1;cbn;congruence. Qed.
Lemma mmap_nth_rev {A B}(f:A->option B) xs ys k y:extra.OPT_MMAP f xs=Some ys ->nth_error ys k=Some y ->exists x,nth_error xs k=Some x /\f x=Some y.
Proof.
revert ys k;induction xs as[|x0 xs IH];intros ys k M N;cbn[extra.OPT_MMAP]in M;[injection M as <-;destruct k;discriminate N|].
destruct(f x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP f xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as <-.
destruct k as[|k];cbn in N|-*;[injection N as <-;exists x0;auto|exact(IH ys' k eq_refl N)].
Qed.
Section Entry.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Lemma entry_ok {F} H(s:state 64 F) f args bd ls rt:H<dimword 64 ->code s=guest_table ->entry_call s f args bd ls rt ->
fcheck isW wreq spec inS stat f=true ->
(forall j r x a,In(j,r)(spec f) ->nth_error args j=Some x ->eval s x=Some(ValWord a) ->w2n a+r<=H) ->
chk isW wreq spec inS stat(params f)(env0 spec f)[] bd=true /\okH H(env0 spec f)(set_locals ls(dec_clock s)) /\sok(params f)(set_locals ls(dec_clock s)).
Proof.
intros Hd C(vs & Av & L & _)Fc Sp;unfold lookup_code in L;rewrite C in L.
unfold fcheck,env0,pname,params in *;destruct(FLOOKUP guest_table f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist & Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
apply andb_true_iff in Fc as(Idx & Ck);split;[exact Ck|].
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(rel_len _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply zip_nth;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
split.
- intros x c p I Lk;apply in_map_iff in I as([j r] & Eq & I);injection Eq as <- <-;cbn[fst snd].
rewrite forallb_forall in Idx;pose proof(Idx(j,r)I)as Lj;apply Nat.ltb_lt in Lj;cbn[fst]in Lj.
destruct(nth_error ps j)as[[x sh]|]eqn:Nj;[|apply nth_error_None in Nj;lia].
change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some(ValWord p))in Lk;rewrite(Look j x sh Nj)in Lk.
destruct(mmap_nth_rev _ _ _ j _ Av Lk)as(xe & Nx & Ex);exact(Sp j r xe p I Nx Ex).
- intros x sh G;destruct(sget_nth ps x sh G)as(j & Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
+ exists v;split;[change(FLOOKUP(FEMPTY |++ ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(rel_nth _ _ j _ _ Rel Nj Nv))].
+ apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);
pose proof(rel_len _ _ Rel);lia.
Qed.
End Entry.

(* ---------- Whole-run soundness over checked activations ---------- *)
Section Global.
Variable isW:funname->bool.
Variable wreq:funname->list(exp 64)->option(list(exp 64*N)).
Variable spec:funname->list(nat*N).
Variable inS:funname->bool.
Variable stat:renv.
Context {F:Type}(H:N)(rb:prog 64)(start:state 64 F)(se0:senv)(en0:renv).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached rb start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Root:chk isW wreq spec inS stat se0 en0 [] rb=true.
Hypothesis HGall:forall q(u:state 64 F),reached rb start q u ->okG H stat u.
Hypothesis Ro:okH H en0 start.
Hypothesis Rs:sok se0 start.
Hypothesis Fall:forall f,inS f=true ->fcheck isW wreq spec inS stat f=true.
(* act b0 e0 q u: site q at state u lies in the activation of body b0 entered at e0, reached through non-summarized calls. *)
Inductive act:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:=
| act0 q u:lreach rb start q u ->act rb start q u
| act1 b0 e0 p s f args bd ls rt q u:act b0 e0 p s ->calls_here p f args ->isW f=false ->entry_call s f args bd ls rt ->
lreach bd(set_locals ls(dec_clock s))q u ->act bd(set_locals ls(dec_clock s))q u.
Lemma reached_lreach p(s:state 64 F) q u:reached rb start p s ->lreach p s q u ->reached rb start q u.
Proof. intros Rp R;induction R as[|p0 s0 q0 u0 R IH L];[exact Rp|exact(reached_child _ _ _ _ _ _ IH(lchild_child _ _ _ _ L))]. Qed.
Lemma call_child p(s:state 64 F) f args bd ls rt:calls_here p f args ->entry_call s f args bd ls rt ->child_run p s bd(set_locals ls(dec_clock s)).
Proof. intros Here En;destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];[exact(called_run _ _ _ _ _ _ _ En)|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. Qed.
Lemma act_reached b0 e0 q(u:state 64 F):act b0 e0 q u ->reached rb start q u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here _ En R].
- exact(reached_lreach rb start q u(reached_root _ _)R).
- exact(reached_lreach _ _ q u(reached_child _ _ _ _ _ _ IH(call_child p s f args bd ls rt Here En))R).
Qed.
Lemma act_step b0 e0 p(s:state 64 F) q u:act b0 e0 p s ->lchild p s q u ->act b0 e0 q u.
Proof.
intros A L;destruct A as[q0 u0 R|b1 e1 p0 s0 f args bd ls rt q0 u0 A0 Here Wf En R];
[apply act0;exact(lrs _ _ _ _ _ _ R L)|exact(act1 _ _ _ _ _ _ _ _ _ _ _ A0 Here Wf En(lrs _ _ _ _ _ _ R L))].
Qed.
Lemma okIx_nil {G}(x:state 64 G):okIx [] x.
Proof. intros i b iv I;destruct I. Qed.
Theorem act_sound b0 e0 q(u:state 64 F):act b0 e0 q u ->exists se env ix,chk isW wreq spec inS stat se env ix q=true /\okH H env u /\okIx ix u /\sok se u.
Proof.
induction 1 as[q u R|b0 e0 p s f args bd ls rt q u A IH Here Wf En R].
- refine(chk_sound isW wreq spec inS stat H rb start C Hd HS _ _ se0 en0 [] q u Root Ro(okIx_nil _)Rs R).
+ intros y sh args tl s Ry;exact(HAall y sh args tl s(reached_lreach rb start _ _(reached_root _ _)Ry)).
+ intros p s Ry;exact(HGall p s(reached_lreach rb start _ _(reached_root _ _)Ry)).
- destruct IH as(se & env & ix & Ap & Op & Oip & Sp).
pose proof(callok_of isW wreq spec inS stat se env ix p f args Ap Here)as Cok.
destruct(scall_site isW wreq spec inS stat H env ix f args s Hd Cok Wf Op Oip(HGall p s(act_reached _ _ _ _ A)))as(Si & Bds).
pose proof(path_code _ _ C _ _(act_reached _ _ _ _ A))as Cs.
destruct(entry_ok isW wreq spec inS stat H s f args bd ls rt Hd Cs En(Fall f Si)Bds)as(Ab & Ob & Sb).
refine(chk_sound isW wreq spec inS stat H bd(set_locals ls(dec_clock s))(Cs:code(set_locals ls(dec_clock s))=guest_table)Hd HS _ _ _ _ [] q u Ab Ob(okIx_nil _)Sb R).
+ intros y sh args0 tl s0 Ry;exact(HAall y sh args0 tl s0(act_reached _ _ _ _(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
+ intros p0 s0 Ry;exact(HGall p0 s0(act_reached _ _ _ _(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En Ry))).
Qed.
(* Every reached site is in a checked activation, or inside a reached summarized (W) call. *)
Theorem reached_split q(u:state 64 F):reached rb start q u ->(exists b0 e0,act b0 e0 q u) \/
exists b0 e0 p s f args bd ls rt,act b0 e0 p s /\calls_here p f args /\isW f=true /\entry_call s f args bd ls rt /\
reached bd(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Step].
- left;exists rb,start;apply act0,lr0.
- destruct IH as[(b0 & e0 & A)|(b0 & e0 & p0 & s0 & f & args & bd & ls & rt & A & Here & Wf & En & Rw)].
+ destruct(child_cases p s q u Step)as[L|(f & args & ls & rt & Here & En & ->)];[left;exists b0,e0;exact(act_step _ _ _ _ _ _ A L)|].
destruct(isW f)eqn:Wf;[right;exists b0,e0,p,s,f,args,q,ls,rt;repeat split;try assumption;apply reached_root|].
left;exists q,(set_locals ls(dec_clock s));exact(act1 _ _ _ _ _ _ _ _ _ _ _ A Here Wf En(lr0 _ _)).
+ right;exists b0,e0,p0,s0,f,args,bd,ls,rt;repeat split;try assumption;exact(reached_child _ _ _ _ _ _ Rw Step).
Qed.
(* Site consequences. *)
Theorem act_store b0 e0 de dv(s:state 64 F) dst v:act b0 e0(panLang.Store de dv)s ->ev_offset de=None ->
eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof. intros A K D V;destruct(act_sound _ _ _ _ A)as(se & env & ix & Ap & Op & Oip & Sp);exact(store_site isW wreq spec inS stat H se env ix de dv s dst v Hd Ap K Op Oip(HGall _ _(act_reached _ _ _ _ A))Sp D V). Qed.
Theorem act_byte b0 e0 de dv(s:state 64 F) dst:act b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. intros A D;destruct(act_sound _ _ _ _ A)as(se & env & ix & Ap & Op & Oip & Sp);exact(byte_site isW wreq spec inS stat H se env ix de dv s dst Hd Ap Op Oip(HGall _ _(act_reached _ _ _ _ A))D). Qed.
Theorem act_wcall b0 e0 q(s:state 64 F) f args:act b0 e0 q s ->calls_here q f args ->isW f=true ->
exists rs,wreq f args=Some rs /\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros A Here Wf;destruct(act_sound _ _ _ _ A)as(se & env & ix & Ap & Op & Oip & Sp).
exact(wcall_site isW wreq spec inS stat H env ix f args s Hd(callok_of isW wreq spec inS stat se env ix q f args Ap Here)Wf Op Oip(HGall _ _(act_reached _ _ _ _ A))).
Qed.
(* The RawRes form: with H<=rec every checked raw store misses the protected frame cells. *)


End Global.
End Qz1242.

Module Qz1243.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1241 Qz1242 Qz101b.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* A static table stays valid along a run whose global keys are preserved. *)
Lemma okG_transfer {F} H stat(s u:state 64 F):okG H stat s ->(forall g c,In(g,c)stat ->FLOOKUP(globals u)g=FLOOKUP(globals s)g) ->okG H stat u.
Proof. intros O K g c p I L;rewrite(K g c I)in L;exact(O g c p I L). Qed.
(* ---------- Globals assigned from alloc(const) within one activation (bn254_init) ---------- *)


Definition gapat(a:prog 64):option(varname*exp 64):=match a with
| panLang.Call(Some(Some(Global,g),None))f[x]=>if bool_decide(f=strlit "alloc") then Some(g,x) else None |_=>None end.
Lemma gapat_sound a g x:gapat a=Some(g,x) ->a=panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x].
Proof.
unfold gapat;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz eqn:?;try discriminate P end).
all:try(injection P as <- <-;match goal with B:bool_decide _=true |- _=>apply bool_decide_spec in B;subst;reflexivity end).
Qed.
Definition gk(d:nat)(k:varname)(p:prog 64):bool:=call_global_check k(preserves_key k d)p.
Definition gpost(d:nat)(a:prog 64)(env:renv):renv:=match gapat a with
| Some(g,x)=>let e':=ck(fun k=>negb(bool_decide(k=g)) && preserves_key k d(strlit "alloc"))env in
match cval x with Some c=>(g,w2n c)::e' |None=>e' end
| None=>ck(fun k=>gk d k a)env end.
Fixpoint gtrack(d:nat)(env:renv)(p:prog 64):bool:=match p with
| Seq a b=>gtrack d env a && gtrack d(gpost d a env)b
| If _ a b=>gtrack d env a && gtrack d env b
| While _ b=>gtrack d(ck(fun k=>gk d k b)env)b
| Dec _ _ _ b=>gtrack d env b
| DecCall _ _ f _ b=>gtrack d(ck(fun k=>preserves_key k d f)env)b
| panLang.Call o f _=>match o with Some(_,Some(_,(_,h)))=>gtrack d(ck(fun k=>preserves_key k d f)env)h |_=>true end
| panLang.Store de dv=>match ev_offset de with Some _=>true |None=>match gform de,vsize [] dv with Some(g,c),Some n=>cmem g(c+8*n)env |_,_=>false end end
| StoreByte de _=>match gform de with Some(g,c)=>cmem g(c+1)env |None=>false end
| _=>true end.


Section GT.
Context {F:Type}(d:nat)(b:prog 64)(e:state 64 F).
Hypothesis C:code e=guest_table.
Hypothesis HAg:forall g x(s:state 64 F),lreach b e(panLang.Call(Some(Some(Global,g),None))(strlit "alloc")[x])s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.








End GT.


(* bn254_init: every raw store lands in its own alloc(6*64) / alloc(44*8) table block, below scratchStart. *)
End Qz1243.

Module Qz1244.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1241 Qz1242 Qz101b Qz2f5 Qz1243.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* Static rooms used by the checker, with the single initializer that assigns each static. *)
Definition statT:renv:=[(strlit "u256_ws",640);(strlit "sha_pad",128);(strlit "pre_hdr_buf",96);(strlit "rmd_x",128);(strlit "rmd_h",40);(strlit "rmd_pad",128);(strlit "b2_v",128)].
Definition stat_init(g:varname):list funname:=
if bool_decide(g=strlit "u256_ws") then[strlit "u256_ws_init"]
else if bool_decide(g=strlit "sha_pad") then[strlit "sha256_init"]
else if bool_decide(g=strlit "pre_hdr_buf") then[strlit "evm_init"]
else if bool_decide(g=strlit "b2_v") then[strlit "blake2_init"]
else[strlit "ripemd160_init"].
Definition sallow(g:varname)(f:funname):bool:=negb(memb f(strlit "main"::stat_init g)).
(* Closed allow-sets: every guest function except g's initializer and main keeps g (vm). *)
Example stat_closed:forallb(fun gc=>forallb(entry_ok(fst gc)(sallow(fst gc)))(functions guestAst))statT=true.
Proof. vm_compute;reflexivity. Qed.
Lemma stat_closed_g g c:In(g,c)statT ->forallb(entry_ok g(sallow g))(functions guestAst)=true.
Proof. intro I;pose proof stat_closed as A;rewrite forallb_forall in A;exact(A(g,c)I). Qed.
(* Reached-site obligation from the startup obligation: a root that keeps every static (vm per root) preserves okG. *)
Definition root_keeps(rb:prog 64):bool:=forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))rb)statT.
Theorem okG_reached {F} H rb(start:state 64 F):code start=guest_table ->root_keeps rb=true ->okG H statT start ->
forall q u,reached rb start q u ->okG H statT u.
Proof.
intros C K O q u R;apply(okG_transfer H statT start u O);intros g c I.
assert(Kg:keeps_key g(sallow g)rb=true)by(unfold root_keeps in K;rewrite forallb_forall in K;exact(K(g,c)I)).
exact(proj2(reached_keeps_key g(sallow g)(stat_closed_g g c I)rb start q u C Kg R)).
Qed.
End Qz1244.

Module Qz1245.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1241 Qz1242 Qz101b Qz2f5 Qz1243.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* ---------- Interval facts for word locals ---------- *)
Definition ienv:=list(varname*(N*N)).
Fixpoint iget(ie:ienv)(x:varname):option(N*N):=match ie with []=>None |(y,b)::r=>if bool_decide(y=x) then Some b else iget r x end.
Definition iok {F}(ie:ienv)(s:state 64 F):=forall x lo hi,In(x,(lo,hi))ie ->exists w,FLOOKUP(locals s)x=Some(ValWord w) /\lo<=w2n w<=hi.
Lemma iget_in ie x b:iget ie x=Some b ->In(x,b)ie.
Proof. induction ie as[|[y c]r IH];cbn;[discriminate|];destruct(bool_decide(y=x))eqn:B;[apply bool_decide_spec in B;subst;intro E;injection E as ->;left;reflexivity|intro E;right;exact(IH E)]. Qed.
(* Relational facts (x,y): local y holds a word not above local x. *)
Definition rok {F}(rl:list(varname*varname))(s:state 64 F):=forall x y wx wy,In(x,y)rl ->
FLOOKUP(locals s)x=Some(ValWord wx) ->FLOOKUP(locals s)y=Some(ValWord wy) ->w2n wy<=w2n wx.
Definition W64:N:=18446744073709551616.
Definition W63:N:=9223372036854775808.
Fixpoint aev(ie:ienv)(rl:list(varname*varname))(e:exp 64):option(N*N):=match e with
| Const c=>Some(w2n c,w2n c)
| Var Local x=>iget ie x
| Op asm.Add[a;b]=>match aev ie rl a,aev ie rl b with Some(la,ha),Some(lb,hb)=>if ha+hb<?W64 then Some(la+lb,ha+hb) else None |_,_=>None end
| Op asm.Sub[a;b]=>match aev ie rl a,aev ie rl b with
| Some(la,ha),Some(lb,hb)=>if hb<=?la then Some(la-hb,ha-lb) else
match a,b with Var Local x,Var Local y=>if existsb(fun p=>bool_decide(fst p=x) && bool_decide(snd p=y))rl then Some(0,ha-lb) else None |_,_=>None end
|_,_=>None end
| Panop Mul[a;Const k]=>match aev ie rl a with Some(la,ha)=>if ha*w2n k<?W64 then Some(la*w2n k,ha*w2n k) else None |None=>None end
| _=>None end.
Lemma aev_sound {F} ie rl(s:state 64 F):iok ie s ->rok rl s ->forall e lo hi v,aev ie rl e=Some(lo,hi) ->eval s e=Some v ->
exists w,v=ValWord w /\lo<=w2n w<=hi.
Proof.
intros O R;fix IH 1;intros e lo hi v A E;destruct e as[c|vk x|es|i e1|nm fl|fn e1|sh e1|e1|e1|bop l|pop l|cm e1 e2|sf e1 e2| | |];cbn[aev]in A;try discriminate A.
- injection A as <- <-;cbn[eval]in E;injection E as <-;exists c;split;[reflexivity|lia].
- destruct vk;try discriminate A;destruct(O x lo hi(iget_in _ _ _ A))as(w & L & B);cbn[eval]in E;rewrite L in E;injection E as <-;exists w;auto.
- destruct bop;try discriminate A;destruct l as[|a[|b[|c rest]]];try discriminate A.
+ destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|discriminate A];destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|discriminate A].
destruct(ha+hb<?W64)eqn:Lt;[|discriminate A];apply N.ltb_lt in Lt;injection A as <- <-.
destruct(add_inputs _ _ _ _ E)as(wa & wb & Ea & Eb & ->).
destruct(IH a la ha _ Aa Ea)as(xa & Qa & Ba);injection Qa as <-;destruct(IH b lb hb _ Ab Eb)as(xb & Qb & Bb);injection Qb as <-.
exists(wa+wb)%w;split;[reflexivity|];rewrite wadd by(unfold W64 in Lt;change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|discriminate A];destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|discriminate A].
cbn[eval extra.OPT_MMAP]in E.
destruct(eval s a)as[va|]eqn:Ea;[|discriminate E];destruct(eval s b)as[vb|]eqn:Eb;[|discriminate E].
destruct(IH a la ha _ Aa Ea)as(xa & -> & Ba);destruct(IH b lb hb _ Ab Eb)as(xb & -> & Bb).
cbn in E;injection E as <-.
assert(Sub:forall lo' hi',lo'<=w2n xa-w2n xb<=hi' ->w2n xb<=w2n xa ->exists w,ValWord(word_sub xa xb)=ValWord w /\lo'<=w2n w<=hi').
{ intros lo' hi' Bd Le;exists(word_sub xa xb);split;[reflexivity|];rewrite word_sub_w2n;[lia|apply WORD_LS;exact Le]. }
destruct(hb<=?la)eqn:Hl;[apply N.leb_le in Hl;injection A as <- <-;apply Sub;lia|].
destruct a as[ |vka xa'| | | | | | | | | | | | | |];try discriminate A;destruct vka;try discriminate A;
destruct b as[ |vkb xb'| | | | | | | | | | | | | |];try discriminate A;destruct vkb;try discriminate A.
destruct(existsb _ rl)eqn:Ex;[|discriminate A];injection A as <- <-.
apply existsb_exists in Ex as([x0 y0] & I & Q);apply andb_true_iff in Q as(Q1 & Q2);apply bool_decide_spec in Q1,Q2;cbn in Q1,Q2;subst.
cbn[eval]in Ea,Eb;pose proof(R _ _ _ _ I Ea Eb)as Le;apply Sub;lia.
- destruct pop;try discriminate A;destruct l as[|a[|b[|c rest]]];try discriminate A.
2:{ destruct b;discriminate A. }
destruct b as[k| | | | | | | | | | | | | | |];try discriminate A.
destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|discriminate A];destruct(ha*w2n k<?W64)eqn:Lt;[|discriminate A];apply N.ltb_lt in Lt;injection A as <- <-.
cbn[eval extra.OPT_MMAP]in E;destruct(eval s a)as[va|]eqn:Ea;[|discriminate E].
destruct(IH a la ha _ Aa Ea)as(xa & -> & Ba);cbn in E;injection E as <-.
exists(xa*k)%w;split;[reflexivity|];rewrite wmul_small by(unfold W64 in Lt;change(dimword 64)with 18446744073709551616;nia);nia.
Qed.
(* ---------- Environment operations ---------- *)
Definition ikill(x:varname)(ie:ienv):ienv:=filter(fun p=>negb(bool_decide(fst p=x)))ie.
Definition iset(ie:ienv)(x:varname)(b:N*N):ienv:=(x,b)::ikill x ie.
Definition iassign(ie:ienv)(rl:list(varname*varname))(x:varname)(e:exp 64):ienv:=
match aev ie rl e with Some b=>iset ie x b |None=>ikill x ie end.
Definition ijoin(a b:ienv):ienv:=flat_map(fun p=>match iget b(fst p)with Some(l2,h2)=>[(fst p,(N.min(fst(snd p))l2,N.max(snd(snd p))h2))] |None=>[] end)a.
Definition isub(a b:ienv):bool:=forallb(fun p=>match iget a(fst p)with Some(l,h)=>(fst(snd p)<=?l) && (h<=?snd(snd p)) |None=>false end)b.
Definition ikeep(pr:varname->bool)(ie:ienv):ienv:=filter(fun p=>pr(fst p))ie.
Lemma iok_filter {F} pr ie(s u:state 64 F):iok ie s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->iok(ikeep pr ie)u.
Proof. intros O K x lo hi I;unfold ikeep in I;apply filter_In in I as(I & P);cbn in P;rewrite(K x P);exact(O x lo hi I). Qed.
Lemma iok_kill {F} x ie(s u:state 64 F):iok ie s ->(forall k,k<>x ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->iok(ikill x ie)u.
Proof.
intros O K y lo hi I;unfold ikill in I;apply filter_In in I as(I & P);cbn in P.
assert(N:y<>x)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
rewrite(K y N);exact(O y lo hi I).
Qed.
Lemma iok_set {F} x b ie(s:state 64 F) w:iok ie s ->fst b<=w2n w<=snd b ->iok(iset ie x b)(set_var x(ValWord w)s).
Proof.
intros O B y lo hi[Eq|I].
- injection Eq as <- Eb;subst b;exists w;split;[exact(setv_here _ _ _)|exact B].
- unfold ikill in I;apply filter_In in I as(I & P);cbn in P.
assert(N:x<>y)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
rewrite setv_other by exact N;exact(O y lo hi I).
Qed.
Lemma iok_join_l {F} a b(s:state 64 F):iok a s ->iok(ijoin a b)s.
Proof.
intros O x lo hi I;unfold ijoin in I;apply in_flat_map in I as([y[l1 h1]] & Ia & Ib);cbn in Ib.
destruct(iget b y)as[[l2 h2]|];[|destruct Ib];destruct Ib as[Eq|[]];injection Eq as <- <- <-.
destruct(O y l1 h1 Ia)as(w & L & B);exists w;split;[exact L|lia].
Qed.
Lemma iok_join_r {F} a b(s:state 64 F):iok b s ->iok(ijoin a b)s.
Proof.
intros O x lo hi I;unfold ijoin in I;apply in_flat_map in I as([y[l1 h1]] & Ia & Ib);cbn in Ib.
destruct(iget b y)as[[l2 h2]|]eqn:G;[|destruct Ib];destruct Ib as[Eq|[]];injection Eq as <- <- <-.
destruct(O y l2 h2(iget_in _ _ _ G))as(w & L & B);exists w;split;[exact L|lia].
Qed.
Lemma iok_sub {F} a b(s:state 64 F):isub a b=true ->iok a s ->iok b s.
Proof.
intros Sb O x lo hi I;unfold isub in Sb;rewrite forallb_forall in Sb;pose proof(Sb _ I)as P;cbn in P.
destruct(iget a x)as[[l h]|]eqn:G;[|discriminate P];apply andb_true_iff in P as(P1 & P2);apply N.leb_le in P1,P2.
destruct(O x l h(iget_in _ _ _ G))as(w & L & B);exists w;split;[exact L|lia].
Qed.
(* ---------- Guard refinement ---------- *)
Section Post.
Variable rl:list(varname*varname).
Definition refT(g:exp 64)(ie:ienv):ienv:=match g with
| Cmp asm.Lower a b=>
let ie1:=match b with Var Local y=>match aev ie rl a,iget ie y with Some(la,_),Some(ly,hy)=>if la+1<=?hy then iset ie y(N.max ly(la+1),hy) else ie |_,_=>ie end |_=>ie end in
match a with Var Local x=>match aev ie rl b,iget ie1 x with Some(_,hb),Some(lx,hx)=>if(1<=?hb) && (lx<=?hb-1) then iset ie1 x(lx,N.min hx(hb-1)) else ie1 |_,_=>ie1 end |_=>ie1 end
| Cmp asm.Less(Var Local x)b=>match aev ie rl b,iget ie x with
| Some(_,hb),Some(lx,hx)=>if(hx<?W63) && (hb<?W63) && (1<=?hb) && (lx<=?hb-1) then iset ie x(lx,N.min hx(hb-1)) else ie |_,_=>ie end
| _=>ie end.
Lemma lower_true {F}(s:state 64 F) a b w:eval s(Cmp asm.Lower a b)=Some(ValWord w) ->w<>n2w 0 ->
exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\w2n va<w2n vb.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lo va vb)eqn:Lo;[exact(proj1(WORD_LO va vb)Lo)|subst w;contradiction Nz;reflexivity].
Qed.
Lemma less_true {F}(s:state 64 F) a b w:eval s(Cmp asm.Less a b)=Some(ValWord w) ->w<>n2w 0 ->
exists va vb,eval s a=Some(ValWord va) /\eval s b=Some(ValWord vb) /\word_lt va vb=true.
Proof.
cbn[eval];destruct(eval s a)as[[[va]| |]|];try discriminate;destruct(eval s b)as[[[vb]| |]|];try discriminate.
intros E Nz;injection E as E;exists va,vb;split;[reflexivity|split;[reflexivity|]];cbn[asm.word_cmp]in E.
destruct(word_lt va vb)eqn:Lt;[reflexivity|subst w;contradiction Nz;reflexivity].
Qed.
Lemma lt_small(va vb:word 64):word_lt va vb=true ->w2n va<W63 ->w2n vb<W63 ->w2n va<w2n vb.
Proof.
intros Lt A B;rewrite word_lt_Zs in Lt;unfold Zs in Lt;change(INT_MIN 64)with W63 in Lt;unfold W63 in *.
destruct(N.leb_spec 9223372036854775808(w2n va));[lia|];destruct(N.leb_spec 9223372036854775808(w2n vb));[lia|].
apply Z.ltb_lt in Lt;lia.
Qed.
Lemma refT_ok {F} g ie(s:state 64 F) w:iok ie s ->rok rl s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->iok(refT g ie)s.
Proof.
intros O R G Nz;destruct g as[ | | | | | | | | | | |cm a b| | | |];try exact O;destruct cm;try exact O.
2:{ destruct(less_true s a b w G Nz)as(va & vb & Ea & Eb & Lt).
cbn[refT];destruct a as[ |vk x| | | | | | | | | | | | | |];try exact O;destruct vk;try exact O.
destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|exact O];destruct(iget ie x)as[[lx hx]|]eqn:Gx;[|exact O].
destruct((hx<?W63) && (hb<?W63) && (1<=?hb) && (lx<=?hb-1))eqn:Cond;[|exact O].
repeat rewrite andb_true_iff in Cond;destruct Cond as(((C1 & C2) & _) & _);apply N.ltb_lt in C1,C2.
destruct(aev_sound ie rl s O R b lb hb _ Ab Eb)as(xb & Qb & Bb);injection Qb as <-.
destruct(O x lx hx(iget_in _ _ _ Gx))as(wx & Lx & Bx);cbn[eval]in Ea;rewrite Lx in Ea;injection Ea as ->.
pose proof(lt_small va vb Lt ltac:(lia) ltac:(lia)) as Ltn.
intros z lo hi[Eq|I];[injection Eq as <- <- <-;exists va;split;[exact Lx|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O z lo hi I). }
destruct(lower_true s a b w G Nz)as(va & vb & Ea & Eb & Lt).
cbn[refT].
set(I1:=match b with Var Local y=>match aev ie rl a,iget ie y with Some(la,_),Some(ly,hy)=>if la+1<=?hy then iset ie y(N.max ly(la+1),hy) else ie |_,_=>ie end |_=>ie end).
assert(O1:iok I1 s).
{ unfold I1;destruct b as[ |vk y| | | | | | | | | | | | | |];try exact O;destruct vk;try exact O.
destruct(aev ie rl a)as[[la ha]|]eqn:Aa;[|exact O];destruct(iget ie y)as[[ly hy]|]eqn:Gy;[|exact O];destruct(la+1<=?hy)eqn:Le;[|exact O].
apply N.leb_le in Le;destruct(aev_sound ie rl s O R a la ha _ Aa Ea)as(xa & Qa & Ba);injection Qa as <-.
destruct(O y ly hy(iget_in _ _ _ Gy))as(wy & Ly & By);cbn[eval]in Eb;rewrite Ly in Eb;injection Eb as ->.
intros z lo hi[Eq|I];[injection Eq as <- <- <-;exists vb;split;[exact Ly|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O z lo hi I). }
clearbody I1.
destruct a as[ |vk x| | | | | | | | | | | | | |];try exact O1;destruct vk;try exact O1.
destruct(aev ie rl b)as[[lb hb]|]eqn:Ab;[|exact O1].
destruct(iget I1 x)as[[lx hx]|]eqn:Gx;[|exact O1];destruct((1<=?hb) && (lx<=?hb-1))eqn:C;[|exact O1].
apply andb_true_iff in C as(_ & C);apply N.leb_le in C.
destruct(aev_sound ie rl s O R b lb hb _ Ab Eb)as(xb & Qb & Bb);injection Qb as <-.
destruct(O1 x lx hx(iget_in _ _ _ Gx))as(wx & Lx & Bx);cbn[eval]in Ea;rewrite Lx in Ea;injection Ea as ->.
intros z lo hi[Eq|I];[injection Eq as <- <- <-;exists va;split;[exact Lx|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O1 z lo hi I).
Qed.
(* else-branch of x==c: x<>c raises the lower bound when it equals c. *)
Definition refF(g:exp 64)(ie:ienv):ienv:=match g with
| Cmp asm.Equal(Var Local x)(Const c)=>match iget ie x with Some(lx,hx)=>if(lx=?w2n c) && (lx+1<=?hx) then iset ie x(lx+1,hx) else ie |None=>ie end
| _=>ie end.
Lemma refF_ok {F} g ie(s:state 64 F):iok ie s ->eval s g=Some(ValWord(n2w 0)) ->iok(refF g ie)s.
Proof.
intros O G;destruct g as[ | | | | | | | | | | |cm a b| | | |];try exact O;destruct cm;try exact O.
destruct a as[ |vk x| | | | | | | | | | | | | |];try exact O;destruct vk;try exact O;destruct b as[c| | | | | | | | | | | | | | |];try exact O.
cbn[refF];destruct(iget ie x)as[[lx hx]|]eqn:Gx;[|exact O];destruct((lx=?w2n c) && (lx+1<=?hx))eqn:C;[|exact O].
apply andb_true_iff in C as(C1 & C2);apply N.eqb_eq in C1;apply N.leb_le in C2.
destruct(O x lx hx(iget_in _ _ _ Gx))as(wx & Lx & Bx).
cbn[eval]in G;rewrite Lx in G;injection G as G;cbn[asm.word_cmp]in G.
assert(Ne:wx<>c)by(intro Q;subst;rewrite bool_decide_eq_true_2 in G by reflexivity;vm_compute in G;discriminate G).
assert(Nw:w2n wx<>w2n c)by(intro Q;apply Ne;apply w2n_11;exact Q).
intros z lo hi[Eq|I];[injection Eq as <- <- <-;exists wx;split;[exact Lx|lia]|].
unfold ikill in I;apply filter_In in I as(I & _);exact(O z lo hi I).
Qed.
End Post.
(* ---------- Statement post-condition ---------- *)
(* Widening: a growing upper bound jumps to the word maximum, a shrinking lower bound to 0. *)
Definition iwiden(a b:ienv):ienv:=flat_map(fun p=>match iget b(fst p)with
| Some(l2,h2)=>[(fst p,(if l2<?fst(snd p) then 0 else fst(snd p),if snd(snd p)<?h2 then(if h2<?W63 then W63-1 else W64-1)else snd(snd p)))] |None=>[] end)a.
Lemma iok_widen {F} a b(s:state 64 F):iok a s ->iok(iwiden a b)s.
Proof.
intros O x lo hi I;unfold iwiden in I;apply in_flat_map in I as([y[l1 h1]] & Ia & Ib);cbn in Ib.
destruct(iget b y)as[[l2 h2]|];[|destruct Ib];destruct Ib as[Eq|[]];injection Eq as <- <- <-.
destruct(O y l1 h1 Ia)as(w & L & B);exists w;split;[exact L|].
pose proof(w2n_lt w)as Lw;change(dimword 64)with 18446744073709551616 in Lw;unfold W64.
destruct(l2<?l1);destruct(N.ltb_spec h1 h2);try destruct(N.ltb_spec h2 W63);unfold W63 in *;lia.
Qed.
Fixpoint ifix(f:ienv->ienv)(n:nat)(J:ienv):option ienv:=match n with O=>None
|S n=>if isub(f J)J then Some J else ifix f n(iwiden J(f J)) end.
Lemma ifix_spec {F} f n J0 J:ifix f n J0=Some J ->isub(f J)J=true /\forall s:state 64 F,iok J0 s ->iok J s.
Proof.
revert J0;induction n as[|n IH];intros J0 E;cbn in E;[discriminate E|].
destruct(isub(f J0)J0)eqn:Sb;[injection E as <-;split;[exact Sb|auto]|].
destruct(IH _ E)as(C & M);split;[exact C|intros s O;apply M,iok_widen,O].
Qed.
Lemma ifix_closed f n J:isub(f J)J=true ->ifix f(S n)J=Some J.
Proof. intro C;cbn;rewrite C;reflexivity. Qed.
Section PostDef.
Variable rl:list(varname*varname).
Fixpoint post(p:prog 64)(ie:ienv){struct p}:ienv:=match p with
| Assign Local x e=>iassign ie rl x e
| Seq a b=>ijoin(post a ie)(post b(post a ie))
| Dec y _ e b=>filter(fun q=>bool_decide(fst q=y))ie++ikill y(post b(iassign ie rl y e))
| If _ a b=>ijoin(post a ie)(post b ie)
| While g b=>match ifix(fun J0=>post b(refT rl g J0))8 ie with Some J1=>J1 |None=>ikeep(fun k=>keeps_local k p)ie end
| DecCall y _ _ _ b=>filter(fun q=>bool_decide(fst q=y))ie++ikill y(post b(ikill y ie))
| _=>ikeep(fun k=>keeps_local k p)ie end.
Definition rlkeep(p:prog 64):bool:=forallb(fun xy=>keeps_local(fst xy)p && keeps_local(snd xy)p && nobind(fst xy)p && nobind(snd xy)p)rl.
End PostDef.
Lemma rlkeep_sub_seq rl a b:rlkeep rl(Seq a b)=true ->rlkeep rl a=true /\rlkeep rl b=true.
Proof.
unfold rlkeep;rewrite !forallb_forall;intro H;split;intros xy I;pose proof(H xy I)as P;cbn[keeps_local nobind]in P;
repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto.
Qed.
Lemma rok_keep {F} rl p(s t:state 64 F) r:rlkeep rl p=true ->rok rl s ->evaluate(p,s)=(r,t) ->normal_end r ->rok rl t.
Proof.
intros K R E N x y wx wy I Lx Ly;unfold rlkeep in K;rewrite forallb_forall in K;pose proof(K(x,y)I)as P;cbn[fst snd]in P.
repeat rewrite andb_true_iff in P;destruct P as(((Kx & Ky) & _) & _).
rewrite(keeps_local_sound x(p,s)Kx r t E N)in Lx;rewrite(keeps_local_sound y(p,s)Ky r t E N)in Ly;exact(R x y wx wy I Lx Ly).
Qed.
Lemma binding_end {F} k sh f args q(s t:state 64 F) r:evaluate(DecCall k sh f args q,s)=(r,t) ->normal_end r ->
exists val u last,child_run(DecCall k sh f args q)s q(set_var k val(set_locals(locals s)u)) /\
evaluate(q,set_var k val(set_locals(locals s)u))=(r,last) /\t=set_locals(res_var(locals last)(k,FLOOKUP(locals s)k))last.
Proof.
intros E Nr;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _) as[vs|] eqn:A;[|injection E as <- _;destruct Nr as[D|[D|D]];discriminate D].
destruct(lookup_code _ _ _) as[[b [ls rt]]|] eqn:L;[|injection E as <- _;destruct Nr as[D|[D|D]];discriminate D].
destruct(clock s=?0) eqn:C;[injection E as <- _;destruct Nr as[D|[D|D]];discriminate D|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_)) as[[r0|] z] eqn:Run;[destruct r0|];
try solve[injection E as <- _;destruct Nr as[D|[D|D]];discriminate D].
destruct(_ && _)%bool eqn:Sh;[|injection E as <- _;destruct Nr as[D|[D|D]];discriminate D];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_)) as[r' last] eqn:Body;injection E as <- <-.
exists v,z,last;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|split;[exact Body|reflexivity]].
Qed.
Theorem post_sound {F} rl(x:prog 64*state 64 F):forall ie r t,rlkeep rl(fst x)=true ->iok ie(snd x) ->rok rl(snd x) ->
evaluate x=(r,t) ->normal_end r ->iok(post rl(fst x)ie)t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn [fst snd];intros ie r t K O R E N.
assert(Desc:forall q u,child_run p st q u ->forall ie' rr v,rlkeep rl q=true ->iok ie' u ->rok rl u ->evaluate(q,u)=(rr,v) ->normal_end rr ->iok(post rl q ie')v).
{ intros q u Step ie' rr v Kq Oq Rq Ev Nv;exact(IH(q,u)(child_decreases _ _ _ _ Step)ie' rr v Kq Oq Rq Ev Nv). }
assert(Dflt:iok(ikeep(fun k=>keeps_local k p)ie)t).
{ apply(iok_filter _ ie st t O);intros k Kk;exact(keeps_local_sound k(p,st)Kk r t E N). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
try exact Dflt.
- (* Dec *) cbn[post].
pose proof E as E0;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e)as[val|]eqn:V;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as <- <-.
assert(Kd:rlkeep rl p=true /\forall xy,In xy rl ->fst xy<>x /\snd xy<>x).
{ unfold rlkeep in K|-*;rewrite forallb_forall in K|-*;split.
- intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto.
- intros xy I;pose proof(K xy I)as P;cbn[nobind keeps_local]in P;repeat rewrite andb_true_iff in P.
destruct P as(((_ & _) & (N1 & _)) & (N2 & _));split;intro Q;[rewrite Q,bool_decide_eq_true_2 in N1 by reflexivity|rewrite Q,bool_decide_eq_true_2 in N2 by reflexivity];discriminate. }
destruct Kd as(Kp & Nx).
assert(Oi:iok(iassign ie rl x e)(set_var x val st)).
{ unfold iassign;destruct(aev ie rl e)as[[lo hi]|]eqn:A.
- destruct(aev_sound ie rl st O R e lo hi val A V)as(w & -> & Bw);exact(iok_set x(lo,hi)ie st w O Bw).
- apply(iok_kill x ie st _ O);intros k Nk;apply setv_other;intro Q;exact(Nk(eq_sym Q)). }
assert(Ri:rok rl(set_var x val st)).
{ intros a b wa wb I La Lb;destruct(Nx(a,b)I)as(Na & Nb);cbn in Na,Nb.
rewrite setv_other in La by(intro Q;exact(Na(eq_sym Q)));rewrite setv_other in Lb by(intro Q;exact(Nb(eq_sym Q)));exact(R a b wa wb I La Lb). }
pose proof(Desc _ _(dec_run _ _ _ _ _ _ V S)_ _ _ Kp Oi Ri B N)as Op.
intros z lo hi I;apply in_app_iff in I as[I|I].
+ apply filter_In in I as(I & P);apply bool_decide_spec in P;cbn in P;subst z.
destruct(O x lo hi I)as(w & L & Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];rewrite L,FLOOKUP_UPDATE;destruct(decide(x=x))as[_|Q];[reflexivity|contradiction Q;reflexivity].
+ unfold ikill in I;apply filter_In in I as(I & P);cbn in P.
assert(Nz:x<>z)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
destruct(Op z lo hi I)as(w & L & Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];destruct(FLOOKUP(locals st)x);[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide(x=z))as[Q|_];[contradiction|exact L]).
- (* Assign *) destruct vk;[|exact Dflt];cbn[post].
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e)as[v|]eqn:V;[|injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|destruct N as[D|[D|D]];discriminate D].
unfold iassign;destruct(aev ie rl e)as[[lo hi]|]eqn:A.
+ destruct(aev_sound ie rl st O R e lo hi v A V)as(w & -> & Bw);exact(iok_set x(lo,hi)ie st w O Bw).
+ apply(iok_kill x ie st _ O);intros k Nk;apply setv_other;intro Q;exact(Nk(eq_sym Q)).
- (* Seq *) cbn[post];destruct(rlkeep_sub_seq rl p1 p2 K)as(K1 & K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+ injection E as <- <-;apply iok_join_l;exact(Desc _ _(seq_left_run p1 p2 st)_ _ _ K1 O R L N).
+ apply iok_join_r.
pose proof(Desc _ _(seq_left_run p1 p2 st)_ _ _ K1 O R L(or_introl eq_refl))as O1.
exact(Desc _ _(seq_right_run _ _ _ _ L)_ _ _ K2 O1(rok_keep rl p1 st u None K1 R L(or_introl eq_refl))E N).
- (* If *) cbn[post].
assert(K12:rlkeep rl p1=true /\rlkeep rl p2=true).
{ unfold rlkeep in K|-*;rewrite forallb_forall in K;split;rewrite forallb_forall;intros xy I;pose proof(K xy I)as P;
cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _).
+ apply iok_join_l;exact(Desc _ _ Step _ _ _(proj1 K12)O R E N).
+ apply iok_join_r;exact(Desc _ _ Step _ _ _(proj2 K12)O R E N).
- (* While *) cbn[post].
destruct(ifix(fun J0=>post rl p(refT rl e J0))8 ie)as[J|]eqn:Fx;[|exact Dflt].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono);pose proof(Mono st O)as OJ.
assert(Kb:rlkeep rl p=true)by(unfold rlkeep in K|-*;rewrite forallb_forall in K|-*;intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;exact P).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D].
destruct(negb _)eqn:Z;[|injection E as <- <-;exact OJ].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as <- <-;destruct N as[D|[D|D]];discriminate D|apply N.eqb_neq in C].
rewrite ?fix_clock_evaluate in E.
assert(Or:iok(refT rl e J)(dec_clock st))by exact(refT_ok rl e J st w OJ R G Nz).
assert(Rd:rok rl(dec_clock st))by exact R.
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
assert(BodyOk:forall rr,o=rr ->normal_end rr ->iok J u).
{ intros rr -> Nr;exact(iok_sub _ _ u Cl(Desc _ _(while_body_run _ _ _ _ G Nz C)_ _ _ Kb Or Rd B Nr)). }
destruct o as[res|].
+ destruct res;
try solve[injection E as <- <-;destruct N as[D|[D|D]];discriminate D];
try solve[injection E as <- <-;exact(BodyOk _ eq_refl(or_intror(or_introl eq_refl)))].
pose proof(BodyOk _ eq_refl(or_intror(or_intror eq_refl)))as Ou.
pose proof(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_intror eq_refl))J _ _ K Ou
(rok_keep rl p(dec_clock st)u _ Kb Rd B(or_intror(or_intror eq_refl)))E N)as Fin.
cbn[post]in Fin;rewrite(ifix_closed _ 7 J Cl)in Fin;exact Fin.
+ pose proof(BodyOk _ eq_refl(or_introl eq_refl))as Ou.
pose proof(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B(or_introl eq_refl))J _ _ K Ou
(rok_keep rl p(dec_clock st)u _ Kb Rd B(or_introl eq_refl))E N)as Fin.
cbn[post]in Fin;rewrite(ifix_closed _ 7 J Cl)in Fin;exact Fin.
- (* DecCall *) cbn[post].
destruct(binding_end _ _ _ _ _ _ _ _ E N)as(val & u & last & Child & Ev & ->).
assert(Kd:rlkeep rl p=true /\forall xy,In xy rl ->fst xy<>x /\snd xy<>x).
{ unfold rlkeep in K|-*;rewrite forallb_forall in K|-*;split.
- intros xy I;pose proof(K xy I)as P;cbn[keeps_local nobind]in P;repeat rewrite andb_true_iff in P;repeat rewrite andb_true_iff;tauto.
- intros xy I;pose proof(K xy I)as P;cbn[nobind keeps_local]in P;repeat rewrite andb_true_iff in P.
destruct P as(((_ & _) & (N1 & _)) & (N2 & _));split;intro Q;[rewrite Q,bool_decide_eq_true_2 in N1 by reflexivity|rewrite Q,bool_decide_eq_true_2 in N2 by reflexivity];discriminate. }
destruct Kd as(Kp & Nx).
assert(Oi:iok(ikill x ie)(set_var x val(set_locals(locals st)u))).
{ apply(iok_kill x ie st _ O);intros k Nk;rewrite setv_other by(intro Q;exact(Nk(eq_sym Q)));reflexivity. }
assert(Ri:rok rl(set_var x val(set_locals(locals st)u))).
{ intros a b wa wb I La Lb;destruct(Nx(a,b)I)as(Na & Nb);cbn in Na,Nb.
rewrite setv_other in La by(intro Q;exact(Na(eq_sym Q)));rewrite setv_other in Lb by(intro Q;exact(Nb(eq_sym Q)));exact(R a b wa wb I La Lb). }
pose proof(Desc _ _ Child _ _ _ Kp Oi Ri Ev N)as Op.
intros z lo hi I;apply in_app_iff in I as[I|I].
+ apply filter_In in I as(I & P);apply bool_decide_spec in P;cbn in P;subst z.
destruct(O x lo hi I)as(w & L & Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];rewrite L;cbn[res_var];rewrite FLOOKUP_UPDATE;destruct(decide(x=x))as[_|Q];[reflexivity|contradiction Q;reflexivity].
+ unfold ikill in I;apply filter_In in I as(I & P);cbn in P.
assert(Nz:x<>z)by(intro Q;subst;rewrite bool_decide_eq_true_2 in P by reflexivity;discriminate P).
destruct(Op z lo hi I)as(w & L & Bw);exists w;split;[|exact Bw].
cbn[locals set_locals];destruct(FLOOKUP(locals st)x);cbn[res_var];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide(x=z))as[Q|_];[contradiction|exact L]).
Qed.
(* ---------- Intra-activation site tracker with intervals ---------- *)
Definition vsz(se:senv)(e:exp 64):option N:=match e with
| RField _(Var Local x)=>match sget se x with Some(Comb shs)=>if forallb(fun sh=>match sh with One=>true |_=>false end)shs then Some 1 else None |_=>None end
| _=>vsize se e end.
Lemma vsz_sound {F} se(s:state 64 F) e vv n:sok se s ->eval s e=Some vv ->vsz se e=Some n ->LENGTH(flatten vv)=n.
Proof.
intros So E V;destruct e as[ | |es|i e1| | | | | | | | | | | |];try exact(vsize_sound se s _ vv n So E V).
cbn[vsz]in V;destruct e1 as[ |vk x| | | | | | | | | | | | | |];try discriminate V;destruct vk;try discriminate V.
destruct(sget se x)as[[| shs|nm]|]eqn:G;try discriminate V;destruct(forallb _ shs)eqn:A;[injection V as <-|discriminate V].
destruct(So x _ G)as(w & L & Sw);cbn[eval]in E;rewrite L in E.
destruct w as[wv|vs|nm fs];cbn in Sw;try discriminate Sw;injection Sw as Sw.
destruct(i<?LENGTH vs)eqn:Li;[injection E as <-|discriminate E];apply N.ltb_lt in Li.
assert(Iv:In(EL i vs)vs).
{ assert(LL:forall l:list(panSem.v 64),LENGTH l=N.of_nat(length l))by(clear;induction l as[|a r IH];cbn[LENGTH length];[reflexivity|rewrite IH;lia]).
rewrite EL_nth by exact Li;apply nth_In;rewrite LL in Li;lia. }
rewrite forallb_forall in A;pose proof(A(shape_of(EL i vs)))as P.
rewrite <-Sw in P;specialize(P(in_map _ _ _ Iv)).
destruct(EL i vs)as[wv| |];cbn in P;try discriminate P;reflexivity.
Qed.
Section Track.
Variable rl:list(varname*varname).
Variable stat:renv.
Definition ipat2(e:exp 64):option(varname*exp 64*word 64):=match e with
| Op asm.Add[Var Local b;Panop Mul[E;Const k]]=>Some(b,E,k) |_=>None end.
Lemma ipat2_sound e b E k:ipat2 e=Some(b,E,k) ->e=Op asm.Add[Var Local b;Panop Mul[E;Const k]].
Proof. unfold ipat2;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <- <-;reflexivity. Qed.
Definition gpat2(e:exp 64):option(varname*exp 64*word 64):=match e with
| Op asm.Add[Var Global g;Panop Mul[E;Const k]]=>Some(g,E,k) |_=>None end.
Lemma gpat2_sound e g E k:gpat2 e=Some(g,E,k) ->e=Op asm.Add[Var Global g;Panop Mul[E;Const k]].
Proof. unfold gpat2;intro P;repeat(match type of P with context[match ?zz with _=>_ end]=>destruct zz;try discriminate P end);injection P as <- <- <-;reflexivity. Qed.
(* Indexed stores: a local base with a room, or a static global base with its static room. *)
Definition iptr(env:renv)(ie:ienv)(e:exp 64)(n:N):bool:=match ipat2 e with
| Some(b,E,k)=>match aev ie rl E with Some(_,h)=>cmem b(h*w2n k+n)env |None=>ptr_ok env e n end
| None=>match gpat2 e with
| Some(g,E,k)=>match aev ie rl E,aget stat g with Some(_,h),Some r=>(h*w2n k+n<=?r) |_,_=>ptr_ok env e n end
| None=>ptr_ok env e n end end.
Lemma iptr_sound {F} H env ie(s:state 64 F) e n a:H<dimword 64 ->okH H env s ->okG H stat s ->iok ie s ->rok rl s ->iptr env ie e n=true ->eval s e=Some(ValWord a) ->w2n a+n<=H.
Proof.
intros Hd O G Oi R P E;unfold iptr in P.
destruct(ipat2 e)as[[[b E0]k]|]eqn:Ip.
2:{ destruct(gpat2 e)as[[[g E0]k]|]eqn:Gp;[|exact(ptr_sound H env s _ n a Hd O P E)].
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(ptr_sound H env s _ n a Hd O P E)].
destruct(aget stat g)as[r|]eqn:Ag;[|exact(ptr_sound H env s _ n a Hd O P E)].
apply N.leb_le in P;pose proof(gpat2_sound e g E0 k Gp)as ->.
destruct(add_inputs _ _ _ _ E)as(pa & mb & Ea & Mb & Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(G _ _ _(aget_in _ _ _ Ag)Ea)as Rm.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(aev_sound ie rl s Oi R E0 lo h ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite wmul_small by exact Mk';lia);rewrite wmul_small by exact Mk';lia. }
destruct(aev ie rl E0)as[[lo h]|]eqn:Ae;[|exact(ptr_sound H env s _ n a Hd O P E)].
pose proof(ipat2_sound e b E0 k Ip)as ->.
destruct(cmem_in _ _ _ P)as(r & Ir & Le).
destruct(add_inputs _ _ _ _ E)as(pa & mb & Ea & Mb & Ed);injection Ed as ->;cbn[eval]in Ea.
pose proof(O _ _ _ Ir Ea)as Rm.
cbn[eval extra.OPT_MMAP]in Mb;destruct(eval s E0)as[ve|]eqn:Ee;[|discriminate Mb].
destruct(aev_sound ie rl s Oi R E0 lo h ve Ae Ee)as(xe & -> & Bx);cbn in Mb;injection Mb as <-.
assert(Mk:w2n xe*w2n k<=h*w2n k)by(apply N.mul_le_mono_r;lia).
assert(Mk':w2n xe*w2n k<dimword 64)by lia.
rewrite wadd by(rewrite wmul_small by exact Mk';lia);rewrite wmul_small by exact Mk';lia.
Qed.
Fixpoint itrk(se:senv)(env:renv)(ie:ienv)(p:prog 64):bool:=match p with
| Seq a b=>rlkeep rl a && itrk se env ie a && itrk se(ck(fun k=>keeps_local k a)env)(post rl a ie)b
| If g a b=>itrk se env(refT rl g ie)a && itrk se env(refF g ie)b
| While g b=>rlkeep rl b && match ifix(fun J0=>post rl b(refT rl g J0))8 ie with
| Some J=>itrk se(ck(fun k=>keeps_local k b)env)(refT rl g J)b |None=>false end
| Dec y sh e b=>itrk((y,sh)::se)(decenv stat y e env)(iassign ie rl y e)b
| DecCall y sh _ _ b=>itrk((y,sh)::se)(ck(neqv y)env)(ikill y ie)b
| panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>itrk(srem key se)(ck(neqv key)env)(ikill key ie)h |_=>true end
| panLang.Store de dv=>match ev_offset de with Some _=>true |None=>match vsz se dv with Some n=>iptr env ie de(8*n) |None=>false end end
| StoreByte de _=>iptr env ie de 1
| _=>true end.
Section TA.
Context {F:Type}(H:N)(b:prog 64)(e:state 64 F).
Hypothesis Hd:H<dimword 64.
Hypothesis HG:forall p(s:state 64 F),lreach b e p s ->okG H stat s.
Hypothesis RK:forall p(s:state 64 F),lreach b e p s ->rok rl s.
Lemma iassign_ok(s:state 64 F) x e0 val ie:iok ie s ->rok rl s ->eval s e0=Some val ->iok(iassign ie rl x e0)(set_var x val s).
Proof.
intros O R V;unfold iassign;destruct(aev ie rl e0)as[[lo hi]|]eqn:A.
- destruct(aev_sound ie rl s O R e0 lo hi val A V)as(w & -> & Bw);exact(iok_set x(lo,hi)ie s w O Bw).
- apply(iok_kill x ie s _ O);intros k Nk;apply setv_other;intro Q;exact(Nk(eq_sym Q)).
Qed.
Lemma itrk_step se env ie p(s:state 64 F) q u:lreach b e p s ->itrk se env ie p=true ->okH H env s ->iok ie s ->sok se s ->lchild p s q u ->
exists se' env' ie',itrk se' env' ie' q=true /\okH H env' u /\iok ie' u /\sok se' u.
Proof.
intros At A O Oi So L;pose proof(RK _ _ At)as R.
destruct L;cbn[itrk]in A;repeat rewrite andb_true_iff in A.
- exists((x,sh)::se),(decenv stat x e0 env),(iassign ie rl x e0);split;[exact A|split;[|split]].
+ exact(decenv_ok(fun _=>false)(fun _ _=>None)(fun _=>[])(fun _=>false)stat H env s x e0 val Hd O(HG _ _ At)H0).
+ exact(iassign_ok s x e0 val ie Oi R H0).
+ exact(sok_cons se s x sh val So(eq_sym H1)).
- exists se,env,ie;split;[tauto|split;[|split];assumption].
- destruct A as((Ka & _) & Ab);exists se,(ck(fun k=>keeps_local k p)env),(post rl p ie);split;[exact Ab|split;[|split]].
+ apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,s)K None u H0(or_introl eq_refl)).
+ exact(post_sound rl(p,s)ie None u Ka Oi R H0(or_introl eq_refl)).
+ exact(sok_SP se s u So(run_keeps_shapes(p,s)None u H0(or_introl eq_refl))).
- destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
+ exists se,env,(refT rl g ie);split;[tauto|split;[exact O|split;[|exact So]]].
apply negb_true_iff in Z;exact(refT_ok rl g ie s w Oi R H0(fun Q=>ltac:(rewrite(proj2(bool_decide_spec _)Q)in Z;discriminate Z))).
+ exists se,env,(refF g ie);split;[tauto|split;[exact O|split;[|exact So]]].
apply negb_false_iff in Z;apply bool_decide_spec in Z;subst w;exact(refF_ok g ie s Oi H0).
- destruct A as(Kb & A);destruct(ifix(fun J0=>post rl p(refT rl g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
exists se,(ck(fun k=>keeps_local k p)env),(refT rl g J);split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;reflexivity.
+ lazymatch goal with G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>exact(refT_ok rl g J s w(Mono s Oi)R G Nz:iok _(dec_clock s)) end.
+ intros x sh G;exact(So x sh G).
- destruct A as(Kb & A);destruct(ifix(fun J0=>post rl p(refT rl g J0))8 ie)as[J|]eqn:Fx;[|discriminate A].
destruct(ifix_spec(F:=F)_ _ _ _ Fx)as(Cl & Mono).
lazymatch goal with Hr:r=None \/r=Some Continue,Ev:evaluate(p,dec_clock s)=(r,u),G:eval s g=Some(ValWord w),Nz:w<>n2w 0 |- _=>
assert(NE:normal_end r)by(destruct Hr as[-> | ->];[left|right;right];reflexivity);
exists se,(ck(fun k=>keeps_local k p)env),J;split;[cbn[itrk];rewrite Kb,(ifix_closed _ 7 J Cl),ck_idem;exact A|split;[|split]];
[apply(okH_keep H env _ s u O);intros k K;exact(keeps_local_sound k(p,dec_clock s)K r u Ev NE)
|refine(iok_sub _ _ u Cl(post_sound rl(p,dec_clock s)(refT rl g J)r u Kb _ R Ev NE));exact(refT_ok rl g J s w(Mono s Oi)R G Nz:iok _(dec_clock s))
|exact(sok_SP se(dec_clock s)u So(run_keeps_shapes(p,dec_clock s)r u Ev NE))] end.
- exists(srem key se),(ck(neqv key)env),(ikill key ie);split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Oi);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ apply(sok_rem se s _ key So);intros x N;rewrite set_var_key by(intro Q;exact(N(eq_sym Q)));reflexivity.
- exists((key,sh)::se),(ck(neqv key)env),(ikill key ie);split;[exact A|split;[|split]].
+ apply(okH_keep H env _ s _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
+ apply(iok_kill key ie s _ Oi);intros k Nk;rewrite set_var_key by(intro Q;exact(Nk(eq_sym Q)));reflexivity.
+ assert(So':sok se(set_locals(locals s)u))by(intros x sh' G;exact(So x sh' G)).
exact(sok_cons se _ key sh val So' H2).
Qed.
Theorem itrk_sound se env ie q(u:state 64 F):itrk se env ie b=true ->okH H env e ->iok ie e ->sok se e ->lreach b e q u ->
exists se' env' ie',itrk se' env' ie' q=true /\okH H env' u /\iok ie' u /\sok se' u.
Proof.
intros A O Oi So R;induction R as[|p s q u R IH L];[exists se,env,ie;auto|].
destruct IH as(se' & env' & ie' & A' & O' & Oi' & S');exact(itrk_step se' env' ie' p s q u R A' O' Oi' S' L).
Qed.
Theorem itrk_store se env ie de dv(s:state 64 F) dst v:itrk se env ie b=true ->okH H env e ->iok ie e ->sok se e ->
lreach b e(panLang.Store de dv)s ->ev_offset de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A O Oi So R K D V;destruct(itrk_sound se env ie _ s A O Oi So R)as(se' & env' & ie' & A' & O' & Oi' & S').
cbn[itrk]in A';rewrite K in A';destruct(vsz se' dv)as[n|]eqn:Vs;[|discriminate A'].
rewrite(vsz_sound se' s dv v n S' V Vs);exact(iptr_sound H env' ie' s de(8*n)dst Hd O'(HG _ _ R)Oi'(RK _ _ R)A' D).
Qed.
End TA.
End Track.
End Qz1245.

Module Qz1246.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1241 Qz1242 Qz101b Qz2f5 Qz1243 Qz1244 Qz1245 Qz101c.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* divmnu footprint: every raw store of its activation ends at or below H, under explicit entry premises. *)
Definition dv_body:=function_body guestFn_divmnu.
Definition dv_ps:=params(strlit "divmnu").
Definition dv_rl:=[(strlit "m",strlit "n")].
Definition dv_env:renv:=[(strlit "q",128);(strlit "r",64)].
Definition dv_ie:ienv:=[(strlit "m",(1,16));(strlit "n",(1,8))].
Example dv_checked:itrk dv_rl statT dv_ps dv_env dv_ie dv_body=true /\
(keeps_local(strlit "m")dv_body && nobind(strlit "m")dv_body && keeps_local(strlit "n")dv_body && nobind(strlit "n")dv_body)=true /\
root_keeps dv_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem divmnu_stores {F}(e s:state 64 F) H de dv dst v:code e=guest_table ->H<dimword 64 ->
okH H dv_env e ->iok dv_ie e ->rok dv_rl e ->sok dv_ps e ->okG H statT e ->
lreach dv_body e(panLang.Store de dv)s ->ev_offset de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros C Hd O Oi R So G Rs K D V.
destruct dv_checked as(A & Kmn & Rk).
repeat rewrite andb_true_iff in Kmn;destruct Kmn as(((Km & Nm) & Kn) & Nn).
assert(HG:forall p(x:state 64 F),lreach dv_body e p x ->okG H statT x).
{ intros p x Rx;exact(okG_reached H dv_body e C Rk G p x(lreach_reached _ _ _ _ Rx)). }
assert(RK:forall p(x:state 64 F),lreach dv_body e p x ->rok dv_rl x).
{ intros p x Rx a b wa wb I La Lb;destruct I as[Eq|[]];injection Eq as <- <-.
rewrite(lreach_lkeep _ _ e p x(proj2(andb_true_iff _ _)(conj Km Nm))Rx)in La.
rewrite(lreach_lkeep _ _ e p x(proj2(andb_true_iff _ _)(conj Kn Nn))Rx)in Lb.
exact(R _ _ wa wb(or_introl eq_refl)La Lb). }
exact(itrk_store dv_rl statT H dv_body e Hd HG RK dv_ps dv_env dv_ie de dv s dst v A O Oi So Rs K D V).
Qed.
End Qz1246.

Module Qz1247.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1241 Qz1242 Qz101b Qz2f5 Qz1243 Qz1244 Qz1245 Qz101c Qz1246 Qz100d.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
(* ---------- Store-free callee closures ---------- *)
Fixpoint subs(p:prog 64):list(prog 64):=p::match p with
| Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>subs b
| Seq a b|If _ a b=>subs a++subs b
| panLang.Call(Some(_,Some(_,(_,h))))_ _=>subs h
| _=>[] end.
Lemma subs_refl p:In p(subs p).
Proof. destruct p;left;reflexivity. Qed.
Lemma subs_trans:forall p q r,In q(subs p) ->In r(subs q) ->In r(subs p).
Proof.
fix IH 1;intros p q r Iq Ir;destruct p;cbn[subs]in Iq|-*;destruct Iq as[<-|Iq];try exact Ir;right;
try match goal with o:option _ |- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-* end;
first[exact(IH _ _ _ Iq Ir)|destruct Iq|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ Iq Ir))].
Qed.
Lemma lchild_sub {F} p(s:state 64 F) q u:lchild p s q u ->In q(subs p).
Proof.
destruct 1;cbn[subs];try(right;apply subs_refl);try(right;apply in_app_iff;left;apply subs_refl);try(right;apply in_app_iff;right;apply subs_refl).
- destruct(negb _);right;apply in_app_iff;[left|right];apply subs_refl.
- left;reflexivity.
Qed.
Lemma lreach_sub {F} root(e:state 64 F) q u:lreach root e q u ->In q(subs root).
Proof. induction 1 as[|p s q u R IH L];[apply subs_refl|exact(subs_trans _ _ _ IH(lchild_sub _ _ _ _ L))]. Qed.
Fixpoint callees(p:prog 64):list funname:=match p with
| Dec _ _ _ b|While _ b=>callees b
| Seq a b|If _ a b=>callees a++callees b
| DecCall _ _ g _ b=>g::callees b
| panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>callees h |_=>[] end
| _=>[] end.
Lemma calls_callees:forall p q f args,In q(subs p) ->calls_here q f args ->In f(callees p).
Proof.
fix IH 1;intros p q f args Iq Here;destruct p;cbn[subs]in Iq;cbn[callees];destruct Iq as[<-|Iq];
try(cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];left;reflexivity);
try match goal with o:option _ |- _=>destruct o as[[d[[t[k h]]|]]|];cbn in Iq|-* end;
first[exact(IH _ _ _ _ Iq Here)|(right;exact(IH _ _ _ _ Iq Here))|destruct Iq
|(apply in_app_iff in Iq;apply in_app_iff;destruct Iq as[Iq|Iq];[left|right];exact(IH _ _ _ _ Iq Here))].
Qed.
Definition bodyof(f:funname):prog 64:=match FLOOKUP guest_table f with Some(_,(b,_))=>b |None=>panLang.Skip end.
Lemma entry_body {F}(s:state 64 F) f args b ls rt:code s=guest_table ->entry_call s f args b ls rt ->b=bodyof f.
Proof.
intros C(vs & _ & L & _);unfold lookup_code in L;rewrite C in L;unfold bodyof.
destruct(FLOOKUP guest_table f)as[[ps[b0 r0]]|];[|discriminate L];destruct(_ && _)%bool;[injection L as <- _ _;reflexivity|discriminate L].
Qed.
Section Closure.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:list funname).
Hypothesis Cs:code start=guest_table.
Hypothesis Croot:forall f,In f(callees root) ->In f C.
Hypothesis Cclosed:forall g f,In g C ->In f(callees(bodyof g)) ->In f C.
Theorem reached_closure q(u:state 64 F):reached root start q u ->lreach root start q u \/exists g,In g C /\In q(subs(bodyof g)).
Proof.
induction 1 as[|p s q u R IH Step];[left;apply lr0|].
pose proof(path_code _ _ Cs _ _ R)as Cp.
destruct(child_cases p s q u Step)as[L|(f & args & ls & rt & Here & En & ->)].
- destruct IH as[A|(g & Ig & Iq)];[left;exact(lrs _ _ _ _ _ _ A L)|right;exists g;split;[exact Ig|exact(subs_trans _ _ _ Iq(lchild_sub _ _ _ _ L))]].
- right;exists f;rewrite(entry_body s f args q ls rt Cp En);split;[|apply subs_refl].
destruct IH as[A|(g & Ig & Ip)].
+ exact(Croot f(calls_callees _ _ f args(lreach_sub _ _ _ _ A)Here)).
+ exact(Cclosed g f Ig(calls_callees _ _ f args Ip Here)).
Qed.
End Closure.
Definition nostore(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>false |_=>true end.
(* divmnu's callees are the store-free leaves nlz32 and div64by32. *)
Definition dvC:=[strlit "nlz32";strlit "div64by32"].
Example dvC_ok:forallb(fun f=>memb f dvC)(callees dv_body)=true /\
forallb(fun g=>forallb(fun f=>memb f dvC)(callees(bodyof g)))dvC=true /\
forallb(fun g=>forallb nostore(subs(bodyof g)))dvC=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
(* Call-level footprint: every raw store reached during a divmnu call ends at or below H. *)
Theorem divmnu_call_stores {G}(e s:state 64 G) H de dv dst v:code e=guest_table ->H<dimword 64 ->
okH H dv_env e ->iok dv_ie e ->rok dv_rl e ->sok dv_ps e ->okG H statT e ->
reached dv_body e(panLang.Store de dv)s ->ev_offset de=None ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros C Hd O Oi R So Gk Rs K D V.
destruct dvC_ok as(A1 & A2 & A3).
destruct(reached_closure dv_body e dvC C
(fun f I=>memb_in f dvC(proj1(forallb_forall _ _)A1 f I))
(fun g f Ig If=>memb_in f dvC(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A2 g Ig)f If))_ _ Rs)as[L|(g & Ig & Iq)].
- exact(divmnu_stores e s H de dv dst v C Hd O Oi R So Gk L K D V).
- exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS.
Qed.
End Qz1247.

Module Qz1248.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb81 Qzb6d Qzb61 Qzb6c Qzb58 Qzb7f Qz77 Qz3c8 Qz921 Qz8d4 Qz400 Qz5f Qz162 Qzb42 Qz42a Qz3c Qz3cc Qz3f1 Qz37e Qz61 Qz3f6 Qz3f5.
Import Parameters.
Import Qzb70 Qzb75 Qzb77 Qzb7a Qzb6d Qzb80 Qzb7b Qzb7f Qzb6c Qzb61 Qz921 Qzb58 Qz3c8 Qz37e Qz5f Qz358 Qz3cb Qz8d4 Qz400 Qzb42 Qzb7d Qz3c6 Qz3cc Qz191 Qz61.
Import alignment.
Import Qzb7b Qzb7f Qz620 Qz61f.
Import Qz3f5.
Import Qzb5a Qz3c9.
Import Qzb73 Qzb74 Qzb6f Qzb6d Qz5f Qzb72 Qz4a.
Import Qzb47 Qzb43 Qz40a Qz43b.
Import Qzb76 Qzb6c Qzb42 Qz61.
Import Qzb68 Qzb69 Qzb6a Qzb5e Qz89f Qz623 Qz3ce Qz2a5 ProtectedGlobal.
Import Qzb67 Qz619.
Import Qzb59 Qzb33 Qzb55 Qz8d5 Qz87c Qz895 Qz908 Qz909 Qz90e Qz6be Qz6bc Qz54c.
Import Qz18 Qz358 Qzb7e Qzb79 Qz3cc Qz3c8 Qz37e.
Import Qzb7c Qz2 Qz387.
Import Qz684.
Import Qzb7d Qz3c Qz305.
Import Qzb78 Qz77 Qz3cb Qz191 Qz427 Qz40c Qz89a Qz39b Qz3f1 Qz3c5.
Import Qzb5f Qzb61 Qzb5d Qzb6b Qzb58 Qz42a Qz921 Qz8d4 Qz162 Qz400 Qz3f2.
Import Qz869.
Import finite_map alist.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz881 Qz883 Qz62b.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz31c Qz31f.
Import Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz400 Qz39b Qz3fc Qz3fa Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.

Import Qz40d Qz407 Qz427 Qzb42.
Import Qz50e Qz3c8 Qz3f6.
Import Qzb47 Qzb46 Qz61e Qz8c.
Import Qzb5d Qzb5e Qz620 Qz61f Qz921 Qz909.
Import Qzb67 Qzb55 Qzb33 Qzb59 Qz8d4 Qz39b Qz42a Qz619 Qz400 Qz3f2 Qz162.
Import panSem.
Import asm.
Import Qzc21 Qzb78 Qz346 Qz684 Qz2f9.
Import Qzb58 Qz42a Qz61f Qz3f3 Qz921 Qz162 Qz5f Qz400 Qz427 Qz3f7 Qz425 Qz89f.
Import Qzb82 Qzb81 Qzb80 Qzb7b Qzb74 Qzb75 Qzb76 Qzb77 Qzb6b Qzb69 Qzb5a Qzb7f Qzb7d Qzb7c Qzb7e Qzb79 Qzb6c Qzb47 Qzb5d Qzb46 Qzb5f Qzb6a Qz102b Qzb61 Qz1033 Qzc3f Qzc3e.
Import Qzb33 Qz8d4 Qz39b Qz40c.
Import Qz3 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d.
Import Qz15d Qz4b Qz63 Qz5 Qz64 Qz15c.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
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
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3e Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz3f1 Qz9a Qz3f4 Qz3f6 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz426 Qz423.
Import Qz412 Qz41a Qz422 Qz3bd.
Import Qz40c Qz61a Qz61d Qz402 Qz407 Qz408 Qz40d.
Import Qz61e Qz620 Qz61f Qz40a Qz357 Qz356.
Import Qz4a Qz71 Qz3ce Qz3c9 Qz3f5 Qz358 Qz94 Qz77 Qz2f9.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qzb59 Qz619.
Import Qzb55 Qzb33 Qz8d4 Qz39b Qz42a Qz624 Qzb46 Qz622 Qz3fa Qz400 Qz3f2 Qz162 Qz909.
Import Base.
Import Qz346 Qz29f Qz46b Qzc00.
Import Qzb59 Qz623 Qz8d5 Qzb67 Qzb5e.
Import Qz1034 Qz1035 Qz872 Qz5e1 Qzb55 Qzb56 Qzb57 Qz3dd Qz328.
Import Qzc35 Qz97 Qza1 Qzc36 Qz50f Qz8cf.
Import Qzc3a Qz369 Qzad Qza6 Qzaa.
Import Qzb3 Qz360 Qzb2 Qz64 Qzb1 Qzb0 Qz36a Qzaf Qzac Qz7f Qz65 Qzc3b Qz4c Qz4d.
Import Qzc49 Qzc4b Qzc47 Qzc3c Qzc15 Qzc03 Qz5 Qz195 Qz50 Qz6c Qz8c.
Import Qzc51 Qzc54 Qzc59 Qz9f Qz63.
Import Qzc4f Qz62 Qz88 Qz3e Qz159 Qz366 Qz60.
Import Qz5d Qz131 Qzb9 Qz5c Qz5e Qz61 Qzc50 Qzc3d Qz18 Qz1b Qz3c Qz71 Qzae Qz49.
Import Qz36b Qzc33 Qza2 Qz39b Qz8db Qz427 Qz40c Qzc01 Qzc34 Qzb33.
Import Qzc42 Qz9ae Qzc5f Qzc41 Qz9a9 Qz9ac Qz9ad Qzc14 Qz5f Qz4b Qz3 Qz1 Qz17 Qz8d4 Qz2f5 Qzc63.

Import Qzc61 Qzc40 Qz89a Qzc3e Qz40a Qz162 Qz46.
Import Qzc37 Qzc45 Qzc46 Qzc4c Qzc5a Qzc5b Qzc5c Qzc3f Qzc64 Qzc60 Qzc62 Qz1037.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque guest_table.
Local Example leaf_item_binding:
leaf_arm=DecCall(strlit "vi")(Comb[One;One;One;One])(strlit "rlp_item")
(item_descriptor_args (strlit "arr")1) after_witness_leaf_item.
Proof. reflexivity. Qed.
Local Transparent guest_table.
Local Example leaf_constructor_lookup:
FLOOKUP guest_table(strlit "node_new_leaf")=
Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],
(function_body guestFn_node_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

(* Companion facts for the witness decoder: cached lengths and node edges, synchronized with the graph induction. *)
Theorem decoded_leaf_cache {F}(s t:state 64 F) hp fp sp arr path path_len flag p n lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->bounded_descriptors s arr 2 lo hi ->hi<dimword 64 ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord path_len;ValWord flag]) ->
has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(leaf_arm,s)=(Some(panSem.Return out),t) ->
exists ptr len,out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\
memory t(hp+n2w 48)%w=panSem.Word ptr /\memory t(hp+n2w 56)%w=panSem.Word len /\
lo<=w2n ptr /\w2n ptr+w2n len<=hi /\memory t hp=panSem.Word(n2w 1) /\memory t(hp+n2w 16)%w=panSem.Word n.
Proof.
intros Map Arena Ord Arr Rows Limit Path P N Run.
pose proof(decode_leaf_node s t hp fp sp path path_len flag p n out Map Arena Ord Path P N Run)
as(Returned & _ & _).
rewrite leaf_item_binding in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & parsed & last & Args & Look & Parse & Tail & ->).
destruct(returned_item_from_descriptor s parsed (strlit "arr") arr 1 2 lo hi
args body ls rt val Map Arr Rows ltac:(lia) Limit Args Look Parse)
as(tag & ptr & len & total & -> & Lo & Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:Qz97.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(item_framed _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)
as(Mapped & Ordered & Pointers & _ & _).
unfold after_witness_leaf_item in Tail.
set(before:=set_var(strlit "vi")(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total])
(set_locals(locals s)parsed))in Tail.
pose proof(proj1 Mapped)as C.
apply after_mpt_guard in Tail;[|exact C].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)
as(values & leaf & le & sh & result & made & last' & Values & Lookup & Construct & Finish & ->).
unfold before in Values;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values.
rewrite !FLOOKUP_UPDATE,Path in Values;injection Values as <-.
change(code before)with(code parsed)in Lookup;unfold lookup_code in Lookup;rewrite C,leaf_constructor_lookup in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
lazymatch type of Construct with evaluate(_,?st)=_=>set(make:=st)in Construct end.
set(fields:=FEMPTY |+ (strlit "nib",ValWord path) |+ (strlit "nlen",ValWord path_len)
|+ (strlit "vptr",ValWord ptr) |+ (strlit "vlen",ValWord len)).
assert(Env:locals make=fields)by reflexivity.
assert(Locals:has_word make(strlit "nib")path /\has_word make(strlit "nlen")path_len /\
has_word make(strlit "vptr")ptr /\has_word make(strlit "vlen")len).
{ unfold has_word;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct Locals as(A & B & X & Y).
pose proof(allocated_trie_leaf_values make made hp path path_len ptr len result C (proj1 Pointers) A B X Y Construct)
as(_ & Ptr & Len).
pose proof(leaf_publishes_tag make made hp path path_len ptr len result C
(proj1 Pointers) A B X Y Construct)as Tag.
assert(Sc:scalar_bindings(map strlit["nib";"nlen";"vptr";"vlen"])make).
{ intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(leaf_fresh make made hp result C (proj1 Pointers) (proj1(proj2 Ordered)) Sc Construct)
as(-> & _ & _ & _).
lazymatch type of Finish with evaluate(_,?st)=_=>set(leaf_entry:=st)in Finish end.
assert(Leaf:has_word leaf_entry(strlit "lf")hp)
by(unfold leaf_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Older:has_word leaf_entry(strlit "p")p /\has_word leaf_entry(strlit "n")n)
by(unfold leaf_entry,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Older as(Pval & Nval).
destruct(return_after_store _ _ _ _ _ _ Finish)as(u & First & Next).
destruct(return_after_store _ _ _ _ _ _ Next)as(v & Second & Return).
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & _).
assert(Lf:has_word u(strlit "lf")hp)by(unfold has_word;now rewrite Lu).
assert(Nf:has_word u(strlit "n")n)by(unfold has_word;now rewrite Lu).
destruct(stored_word leaf_entry u _ (Var Local(strlit "p")) _ _ (increment_eval leaf_entry _ _ (n2w 8) Leaf) Pval First)as(_ & _ & Keep1).
destruct(stored_word u v _ (Var Local(strlit "n")) _ _ (increment_eval u _ _ (n2w 16) Lf) Nf Second)as(_ & Stored2 & Keep2).
pose proof(f_equal (@memory _ _) (returned_empty_locals _ _ _ _ Return):memory last'=memory v)as Mem.
assert(Keep:forall off,off=48 \/off=56 ->memory v(hp+n2w off)%w=memory made(hp+n2w off)%w).
{ intros off [->| ->];rewrite Keep2,Keep1;try reflexivity;
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
exists ptr,len;split;[exact Returned|split;[|split;[|split;[exact Lo|split;[exact Hi|split]]]]].
- change(memory last'(hp+n2w 48)%w=panSem.Word ptr);rewrite Mem,Keep;[exact Ptr|auto].
- change(memory last'(hp+n2w 56)%w=panSem.Word len);rewrite Mem,Keep;[exact Len|auto].
- change(memory last' hp=panSem.Word(n2w 1));rewrite Mem,Keep2,Keep1;[exact Tag| |].
all:intro E;rewrite <-(proj1 WORD_ADD_0 hp)in E at 1;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- change(memory last'(hp+n2w 16)%w=panSem.Word n);rewrite Mem;exact Stored2.
Qed.
Definition decoded_extras {F}(s:state 64 F)(live:word 64->Prop) kinds:=
holds(indexed_cache_nodes live)(memory s) /\witness_edges s live kinds.
(* Words below the old heap pointer are unchanged: the extras of the old nodes persist. *)
Lemma decoded_extras_old {F}(s t:state 64 F) hp live kinds:trie_blocks(w2n hp)live kinds ->decoded_extras s live kinds ->
old_heap_words s t hp ->decoded_extras t live kinds.
Proof.
intros Blocks (Cache & Edges) Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=trie_block_bytes(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite frame_slot_offset by lia;lia. }
split.
- apply(holds_local (indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n & I & ->);apply Field;[assumption|pose proof(trie_minimum_block(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite Field by(first[exact I|rewrite K;cbn[trie_block_bytes];lia]);exact E.
+ intros i B;unfold slot_at,slot_address;rewrite Field by(first[exact I|rewrite K;cbn[trie_block_bytes];lia]);exact(E i B).
Qed.
(* Extending the live set by a fresh node whose own extras hold. *)
Lemma decoded_extras_extend {F}(s:state 64 F) live kinds base k:decoded_extras s live kinds ->~live base ->
aligned 3 base ->ordinaryDomain(base+n2w 16)%w ->w2n(theWord(memory s(base+n2w 16)%w))<=heapEnd ->
match k with hashed_block=>True|extension_block=>theWord(memory s(base+n2w 48)%w)<>base
|branch_block=>forall i,i<16 ->slot_at(memory s)base i<>base|leaf_block=>True end ->
decoded_extras s(fun n=>live n \/n=base)(extended_kind kinds base k).
Proof.
intros(Cache & Edges) Fresh Al Dom Len Own;split.
- intros n [I| ->];[exact(Cache n I)|exact(conj Al(conj Dom Len))].
- intros n [I| ->].
+ unfold extended_kind;destruct(decide(n=base))as[->|_];[contradiction|exact(Edges n I)].
+ unfold extended_kind;destruct(decide(base=base))as[_|N];[exact Own|contradiction].
Qed.
Lemma fresh_cache_domain(base:word 64):sourceBase<=w2n base ->w2n base+32<=scratchStart ->aligned 3 base ->ordinaryDomain(base+n2w 16)%w.
Proof.
intros Low High Al;assert(P:w2n(base+n2w 16)%w=w2n base+16)by(apply frame_slot_offset;change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia).
apply heap_word_access;[rewrite P;lia|rewrite P;lia|].
apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
change((w2n base+16)mod 8=0);rewrite N.add_mod by discriminate;rewrite Al;reflexivity.
Qed.
Local Lemma trie_blocks_raise hp upper kinds live:
hp<=upper ->trie_blocks hp live kinds ->trie_blocks upper live kinds.
Proof.
intros Grow [Fit Sep];split;[intros n In;exact(N.le_trans _ _ _ (Fit n In)Grow)|exact Sep].
Qed.
Local Lemma fresh_kind_extends (hp base:word 64) kinds live kind:
trie_blocks(w2n hp)live kinds ->w2n hp<=w2n base ->
forall node,live node ->(live node \/node=base) /\extended_kind kinds base kind node=kinds node.
Proof.
intros(Fit & _) Grow n In;split;[left;exact In|].
unfold extended_kind;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn [trie_block_bytes]in Fit;lia.
Qed.
End Qz1248.

Module Qz1249.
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
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz40c Qz46 Qz40a Qz89e Qz891.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.

Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz2a5 Qz8a1.

Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca.

Import Qz8cb Qz4ca Qz49 Qz2a0 Qz191 Qz8ce Qz313 Qz8c Qz1a2.
Import Qz8d1.
Import Qz8d6 Qz8d7 Qz8d2 Qz8d5 Qz8d4.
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

Import alignment.
Import finite_map alist.
Import panSem.
Import asm.

Import Base.
Import alignment.
Import Qz8d7 Qz8ce Qz1037 Qz1035 Qz1248 Qz427 Qz40c Qzb55 Qzb33 Qzb59 Qz8d5 Qz89f Qz3fc Qz162 Qz39b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* The memory part of dv_pool as one heap assertion over cells inside live node blocks, so that frame lemmas
   (key conversion, handle store) apply to it at once. *)
Definition node_cells(kinds:word 64->trie_block_kind)(live:word 64->Prop)(a:word 64):Prop:=exists n,live n /\w2n n<=w2n a /\w2n a+8<=w2n n+trie_block_bytes(kinds n).
Definition edges_at(m:word_heap)(kinds:word 64->trie_block_kind)(live:word 64->Prop):Prop:=forall n,live n ->match kinds n with
|hashed_block=>True|extension_block=>theWord(m(n+n2w 48)%w)<>n
|branch_block=>forall i,i<16 ->slot_at m n i<>n|leaf_block=>True end.
Definition dv_memory(hp:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=node_cells kinds live;holds:=fun m=>holds(trie_graph_assertion kinds live)m /\holds(disjoint_values hp kinds live)m /\
holds(indexed_cache_nodes live)m /\edges_at m kinds live /\(forall n,live n ->w2n n+trie_block_bytes(kinds n)<=w2n hp)|}.
intros m m' Same(G & V & C & E & B).
assert(Field:forall n o,live n ->o+8<=trie_block_bytes(kinds n) ->m'(n+n2w o)%w=m(n+n2w o)%w).
{ intros n o In Fit;apply Same;exists n;split;[exact In|].
pose proof(B n In);pose proof(w2n_lt hp);assert(P:w2n(n+n2w o)%w=w2n n+o)by(apply frame_slot_offset;lia).
rewrite P;lia. }
split;[|split;[|split;[|split;[|exact B]]]].
- apply(holds_local _ m m');[|exact G];intros a(n & In & Edge).
pose proof(B n In);pose proof(w2n_lt hp);destruct(structural_word_in_block(kinds n)n a ltac:(lia) Edge);apply Same;exists n;split;[exact In|lia].
- apply(holds_local _ m m');[|exact V];intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(n & off & In & -> & Fit & _);exact(Field n off In Fit).
- apply(holds_local _ m m');[|exact C];intros a(n & In & ->);apply Field;[exact In|pose proof(trie_minimum_block(kinds n));lia].
- intros n In;pose proof(E n In)as En;destruct(kinds n)eqn:K;try exact En.
+ rewrite Field by(first[exact In|rewrite K;cbn[trie_block_bytes];lia]);exact En.
+ intros i I;unfold slot_at,slot_address;rewrite Field by(first[exact In|rewrite K;cbn[trie_block_bytes];lia]);exact(En i I).
Defined.

Lemma dv_pool_memory {F}(s:state 64 F) hp live kinds:dv_pool s hp live kinds <->
heap_ptr_at s hp /\trie_blocks(w2n hp)live kinds /\(forall n,live n ->w2n sponge_frontier+16<=w2n n) /\holds(dv_memory hp kinds live)(memory s).
Proof.
split.
- intros(H & B & G & Fl & V & C & E);split;[exact H|split;[exact B|split;[exact Fl|]]].
exact(conj G(conj V(conj C(conj E(proj1 B))))).
- intros(H & B & Fl & G & V & C & E & _);exact(conj H(conj B(conj G(conj Fl(conj V(conj C E)))))).
Qed.
(* Its cells lie in live node blocks: below the heap pointer and above the key workspace. *)
Lemma dv_memory_footprint hp kinds live out:trie_blocks(w2n hp)live kinds ->(forall n,live n ->key_workspace_end out<=w2n n) ->
owned_below(dv_memory hp kinds live)hp /\hash_permissions(dv_memory hp kinds live)sponge_state_address sponge_pad_address out.
Proof.
intros(Fit & _) Above.
assert(Range:forall a,cells(dv_memory hp kinds live)a ->key_workspace_end out<=w2n a /\w2n a+8<=w2n hp).
{ intros a(n & In & L & U);specialize(Fit n In);specialize(Above n In);lia. }
split;[intros a R;exact(proj2(Range a R))|apply above_key_workspace;intros a R;exact(proj1(Range a R))].
Qed.
(* Handle cells [h,h+16) avoid every nonempty value footprint. *)
Definition handle_values_apart(m:word_heap)(h:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop):Prop:=
forall n off,live n ->trie_value_offset(kinds n)=Some off ->
(n2w 0<+theWord(m(n+n2w(off+8))%w))%w=true ->
value_end(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))<=w2n h \/w2n h+16<=w2n(byte_align(theWord(m(n+n2w off)%w))).
Definition witness_memory(h hp:word 64)(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=node_cells kinds live;holds:=fun m=>holds(dv_memory hp kinds live)m /\handle_values_apart m h kinds live|}.
intros m m' Same(D & A);split;[exact(holds_local(dv_memory hp kinds live)m m' Same D)|].
destruct D as(_ & _ & _ & _ & B).
assert(Field:forall n o,live n ->o+8<=trie_block_bytes(kinds n) ->m'(n+n2w o)%w=m(n+n2w o)%w).
{ intros n o In Fit;apply Same;exists n;split;[exact In|].
pose proof(B n In);pose proof(w2n_lt hp);assert(P:w2n(n+n2w o)%w=w2n n+o)by(apply frame_slot_offset;lia).
rewrite P;lia. }
intros n off In Key;assert(Fit:off+16<=trie_block_bytes(kinds n))by(destruct(kinds n);cbn[trie_value_offset trie_block_bytes]in Key|-*;try discriminate;injection Key as <-;lia).
rewrite !Field by(first[exact In|lia]);exact(A n off In Key).
Defined.
Lemma witness_memory_raise h hp hp' kinds live m:w2n hp<=w2n hp' ->holds(witness_memory h hp kinds live)m ->holds(witness_memory h hp' kinds live)m.
Proof.
intros G((Gr & V & C & E & B) & A);split;[|exact A].
split;[exact Gr|split;[exact(dv_raise hp hp' kinds live m G V)|split;[exact C|split;[exact E|intros n In;pose proof(B n In);lia]]]].
Qed.




(* Key binding: the nibble-key conversion writes only the key workspace and fresh heap. *)


(* The replacement state before the final handle store, and the store itself. *)
Definition witness_returned_root {F}(s:state 64 F) h root:=exists hp out sec live kinds,
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\(forall n,live n ->key_workspace_end out<=w2n n) /\
(forall n,live n ->w2n n+trie_block_bytes(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
trie_blocks(w2n hp)live kinds /\(forall n,live n ->w2n sponge_frontier+16<=w2n n) /\
holds(witness_memory h hp kinds live)(memory s) /\memory s(h+n2w 8)%w=Word sec /\live_child live root.






(* The setter spine: key binding, the update arm (supplied per arm), and the final handle publication. *)
End Qz1249.

Module Qz124a.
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
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz40c Qz46 Qz40a Qz89e Qz891.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.

Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db.
Import Qz2a5 Qz8a1.

Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca.

Import Qz8cb Qz4ca Qz49 Qz2a0 Qz191 Qz8ce Qz313 Qz8c Qz1a2.
Import Qz8d1.
Import Qz8d6 Qz8d7 Qz8d2 Qz8d5 Qz8d4.
Import alist.
Import finite_map.
Import option.
Import alignment.
Import Parameters SourceSemantics.
Import panSem.
Import asm.

Import Base.
Import Qz8d7 Qz8ce Qz1037 Qz1035 Qz427 Qz40c Qzb55 Qzb33 Qzb59 Qz8d5 Qz89f Qz3fc Qz162 Qz39b.
Import Qz1249 Qz874 Qz319 Qz1ad Qz1248 Qz328 Qz63 Qzc36 Qz1c8.
Import alignment.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma fresh_word_domain(base:word 64) o:sourceBase<=w2n base ->o mod 8=0 ->w2n base+o+8<=scratchStart ->aligned 3 base ->ordinaryDomain(base+n2w o)%w.
Proof.
intros Low Om High Al;assert(P:w2n(base+n2w o)%w=w2n base+o)by(apply frame_slot_offset;change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia).
apply heap_word_access;[rewrite P;lia|rewrite P;lia|].
apply aligned_iff;rewrite P;apply aligned_iff in Al;change(w2n base mod 8=0)in Al.
change((w2n base+o)mod 8=0);rewrite N.add_mod by discriminate;rewrite Al,Om;reflexivity.
Qed.
(* A setter value (ptr,len) that may be stored into a new leaf: a disjoint_values footprint against the live nodes,
   clear of the handle cells. *)
Definition setter_value(hp h:word 64) kinds (live:word 64->Prop)(ptr len:word 64):Prop:=
dv_range hp kinds live ptr len /\((n2w 0<+len)%w=true ->value_end ptr len<=w2n h \/w2n h+16<=w2n(byte_align ptr)).
(* The witness state inside a setter: witness_returned_root without the root, plus the value being stored. *)


(* node_new_leaf in a witness setter: the fresh leaf (null cache, the setter value) joins the pool. *)
End Qz124a.

Module Qz124b.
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
Import Qz8d7.
Import Qz90e Qz90f Qz90c.
Import alignment.
Import Qz908 Qz909 Qz895 Qz87e.
Definition indexed_path_witness {F}(s:state 64 F)h hp out dst root sec live kinds:=
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals s)(strlit "mpt_key_scratch")=Some(ValWord dst) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\w2n dst+16<=w2n h /\(forall n,live n ->w2n h+16<=w2n n) /\
holds(trie_handle h root sec)(memory s) /\trie_blocks(w2n hp)live kinds /\holds(trie_graph_assertion kinds live)(memory s) /\live_child live root /\separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(w2n h+16)live kinds.
Import Qz1249 Qz124a Qz1037 Qz909 Qz908 Qz90f Qz90c Qz87e Qz87c Qz162.
(* The witness setter graph with its key paths: every path block's slice is a nibble slice below hp, disjoint
   from the live blocks, and above the key workspace. *)
Definition witness_path_graph_at {F}(s:state 64 F)(h hp out root sec:word 64) live kinds:=
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\(forall n,live n ->key_workspace_end out<=w2n n) /\
(forall n,live n ->w2n n+trie_block_bytes(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
trie_blocks(w2n hp)live kinds /\(forall n,live n ->w2n sponge_frontier+16<=w2n n) /\
holds(witness_memory h hp kinds live)(memory s) /\holds(trie_handle h root sec)(memory s) /\live_child live root /\
separated_graph_paths s(w2n hp)live kinds /\path_cells_above s(key_workspace_end out)live kinds.
Definition witness_path_graph {F}(s:state 64 F)(h:word 64):=exists hp out root sec live kinds,witness_path_graph_at s h hp out root sec live kinds.


(* After the key conversion: the graph and its paths at the new heap pointer, and the fresh key buffer. *)
End Qz124b.

Module Qz124c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz124b Qz1249 Qz39b Qz89c Qz895 Qz908 Qz90e Qz909 Qz1035 Qz63 Qz8d4 Qz46 Qz162 Qz1037 Qz89f.
Open Scope N_scope.

Definition witness_path_cells {F}(s:state 64 F) live kinds : footprint:=fun a=>
exists n key len,live n /\path_block(kinds n) /\memory s(n+n2w 32)%w=panSem.Word key /\
memory s(n+n2w 40)%w=panSem.Word len /\nibble_cells key(w2n len)a.

Theorem witness_paths_frame_writes {F}(s t:state 64 F) h hp next out root sec live kinds p r writes:
witness_path_graph_at s h hp out root sec live kinds ->heap_ptr_at t next ->w2n hp<=w2n next ->
FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->
evaluate(p,s)=(r,t) ->writes_within writes(memory s)(memory t) ->
disjoint_cells(cells(witness_memory h hp kinds live))writes ->
disjoint_cells(cells(trie_handle h root sec))writes ->
disjoint_cells(witness_path_cells s live kinds)writes ->
witness_path_graph_at t h next out root sec live kinds.
Proof.
intros(Hp & Hash & Size & Low & Above & Apart & Blocks & Floor & Mem & Handle & Child & Paths & Keys)
Next Growth HashSlot Run Changed Nodes Header Slices.
assert(Field:forall n,live n ->path_block(kinds n) ->forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In Kind off Off;apply Changed;intro Hit;refine(Nodes (n+n2w off)%w _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Fit.
destruct Kind as[K|K];rewrite K in Fit|-*;cbn[trie_block_bytes]in Fit|-*;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Next|split;[now rewrite HashSlot|split;[lia|split;[exact Low|split;[exact Above|split;[exact Apart|]]]]]].
split;[destruct Blocks as(Fit & Distinct);split;[intros n In;specialize(Fit n In);lia|exact Distinct]|split;[exact Floor|]].
split;[apply(witness_memory_raise h hp next _ _ _ Growth);exact(heap_frame _ _ _ _ Changed Nodes Mem)|].
split;[exact(heap_frame _ _ _ _ Changed Header Handle)|split;[exact Child|]].
split.
- intros n In Kind;destruct(Paths n In Kind)as(key & len & P & L & Slice & Sep).
exists key,len;rewrite(Field n In Kind 32(or_introl eq_refl)),(Field n In Kind 40(or_intror eq_refl)).
split;[exact P|split;[exact L|split;[|exact Sep]]].
destruct Slice as[Zero|Bytes];[now left|right].
assert(Protected:disjoint_cells(nibble_cells key(w2n len))writes).
{ intros a A Hit;refine(Slices a _ Hit);exists n,key,len;auto. }
destruct(frame_key_slice s t p r key len _ writes Run Bytes Changed Protected)as(Fit & Nibs);split;[lia|exact Nibs].
- intros n In Kind key len P L;rewrite(Field n In Kind 32(or_introl eq_refl))in P;
rewrite(Field n In Kind 40(or_intror eq_refl))in L;exact(Keys n In Kind key len P L).
Qed.
End Qz124c.

Module Qz124d.
Import Base.
Import words.
Import panSem.
Import Qz124c Qz124b Qz1249 Qz39b Qz89c Qz895 Qz908 Qz90e Qz909 Qz1035 Qz63 Qz8d4 Qz46 Qz162 Qz1037 Qz89f.

Open Scope N_scope.

Definition replay_buffer_away {F}(s:state 64 F) h hp root sec live kinds (writes:footprint):=
disjoint_cells(cells(witness_memory h hp kinds live))writes /\
disjoint_cells(cells(trie_handle h root sec))writes /\disjoint_cells(witness_path_cells s live kinds)writes.

Lemma fresh_replay_buffer_away {F}(s:state 64 F) h hp out root sec live kinds writes:
witness_path_graph_at s h hp out root sec live kinds ->
(forall a,writes a ->w2n hp<=w2n a) ->
replay_buffer_away s h hp root sec live kinds writes.
Proof.
intros(_ & _ & Room & Low & Above & _ & Blocks & _ & _ & _ & _ & Paths & _) Fresh.
destruct(dv_memory_footprint hp kinds live out Blocks Above)as(Nodes & _).
destruct(setter_handle_footprint h root sec hp out Room Low)as(Handle & _).
split;[intros a Cell Write;specialize(Nodes a Cell);specialize(Fresh a Write);lia|split].
- intros a Cell Write;specialize(Handle a Cell);specialize(Fresh a Write);lia.
- intros a(n & k & l & In & Pb & K & L & Cell) Write.
destruct(Paths n In Pb)as(key & len & P & Size & Slice & _).
rewrite K in P;injection P as <-;rewrite L in Size;injection Size as <-.
destruct Slice as[->|(Fit & _)].
+ destruct Cell as(i & Bound & _);change(i<0)in Bound;lia.
+ pose proof(nibble_cells_below k l (w2n hp)a Fit(w2n_lt hp)Cell);specialize(Fresh a Write);lia.
Qed.

Import finite_map.
Import string.
Import mlstring.
Import Ast.
Import Qz4b Qz5 Qz3 Qz19d Qz1.

Theorem returning_replay_buffer {F}(s t:state 64 F)h hp out root sec live kinds bytes ret:
code s=guest_table ->w2n hp<=w2n heap_limit ->has_word s(strlit "n")bytes ->
witness_path_graph_at s h hp out root sec live kinds ->
evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return ret),t) ->
let next:=heap_next hp bytes in
ret=ValWord hp /\w2n hp+w2n bytes<=w2n next /\
witness_path_graph_at t h next out root sec live kinds /\
replay_buffer_away t h next root sec live kinds (fun a=>w2n hp<=w2n a).
Proof.
intros C Lim Narg Graph Run next.
destruct(heap_alloc_return s t bytes ret C Narg Run)as(base & P & Grow & Max & Return & Mem & G).
pose proof(proj1 Graph)as Hp;unfold heap_ptr_at in Hp;rewrite Hp in P;injection P as <-.
specialize(Grow Lim);fold next in Grow,G.
split;[exact Return|split;[exact Grow|split]].
- refine(witness_paths_frame_writes s t h hp next out root sec live kinds _ _ (fun _=>False)
Graph _ ltac:(lia) _ Run _ _ _ _).
+ unfold heap_ptr_at;rewrite G,FLOOKUP_UPDATE;reflexivity.
+ rewrite G,FLOOKUP_UPDATE;reflexivity.
+ intros a _;now rewrite Mem.
+ intros a _ Void;exact Void.
+ intros a _ Void;exact Void.
+ intros a _ Void;exact Void.
- destruct(fresh_replay_buffer_away s h hp out root sec live kinds _ Graph(fun a H=>H))as(Nodes & Handle & Slices).
split;[exact Nodes|split;[exact Handle|]].
unfold witness_path_cells in *;now rewrite Mem.
Qed.
End Qz124d.

Module Qz124e.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz124b Qz1249 Qz39b Qz89c Qz895 Qz908 Qz90e Qz909 Qz1035 Qz63 Qz8d4 Qz46 Qz162 Qz1037 Qz89f.
Open Scope N_scope.

Import Ast.
Import Qz5 Qz3 Qz1 Qz19d.
Import words alignment.
Import Qz90f Qz124c Qz124d Qz4b.
Lemma allocated_window_away {F}(s t:state 64 F)h hp out root sec live kinds bytes ret:
code s=guest_table ->w2n hp<=w2n heap_limit ->aligned 3 hp ->has_word s(strlit "n")bytes ->
witness_path_graph_at s h hp out root sec live kinds ->
evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return ret),t) ->
replay_buffer_away t h (heap_next hp bytes) root sec live kinds (fun a=>w2n hp<w2n a+8).
Proof.
intros C Lim Al Narg Graph Run.
destruct(heap_alloc_return s t bytes ret C Narg Run)as(base & P & Grow & Max & Return & Mem & G).
pose proof Graph as(_ & _ & Room & Low & Above & _ & Blocks & _ & _ & _ & _ & Paths & _).
destruct(dv_memory_footprint hp kinds live out Blocks Above)as(Nodes & _).
destruct(setter_handle_footprint h root sec hp out Room Low)as(Handle & _).
split;[intros a A Bad;specialize(Nodes a A);lia|split].
- intros a A Bad;specialize(Handle a A);lia.
- intros a(n & key & len & In & Kind & K & L & Cell)Bad;rewrite Mem in K,L.
destruct(Paths n In Kind)as(k & l & Pk & Pl & V & _).
rewrite K in Pk;injection Pk as <-;rewrite L in Pl;injection Pl as <-.
destruct V as[->|Slice].
+ destruct Cell as(i & Bound & _);change(i<0)in Bound;lia.
+ pose proof(nibble_word_extent key len hp a Al(proj1 Slice)Cell);lia.
Qed.
End Qz124e.

Module Qz124f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Open Scope N_scope.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1242.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque guest_table guestAst evaluate dispatcher.
Definition g1W:=map strlit["divmnu";"memzero";"memcpy";"st_be64";"st_be32";"u256_to_be32";"buffer_read";"keccak256";"alloc";"heap_mark";"heap_release";"charge_gas"].
Definition isW1 f:=memb f g1W.
Definition cn(e:exp 64):option N:=option_map(fun w=>w2n w)(cval e).
Definition wreq1(f:funname)(args:list(exp 64)):option(list(exp 64*N)):=
if bool_decide(f=strlit "memzero") then match args with [d;n]=>option_map(fun k=>[(d,k)])(cn n) |_=>None end
else if bool_decide(f=strlit "memcpy") then match args with [d;_;n]=>option_map(fun k=>[(d,k)])(cn n) |_=>None end
else if bool_decide(f=strlit "st_be64") then match args with [d;_]=>Some[(d,8)] |_=>None end
else if bool_decide(f=strlit "st_be32") then match args with [d;_]=>Some[(d,4)] |_=>None end
else if bool_decide(f=strlit "u256_to_be32") then match args with [_;d]=>Some[(d,32)] |_=>None end
else if bool_decide(f=strlit "buffer_read") then match args with [_;_;_;n;d]=>option_map(fun k=>[(d,k)])(cn n) |_=>None end
else if bool_decide(f=strlit "keccak256") then match args with [_;_;d]=>Some[(d,32)] |_=>None end
else if bool_decide(f=strlit "divmnu") then match args with [q;r;_;_;_;_]=>Some[(q,128);(r,64)] |_=>None end
else if memb f(map strlit["alloc";"heap_mark";"heap_release";"charge_gas"]) then Some[] else None.






(* Representative precompile: pre_bls_g1_add with its nested point helpers g1_ and field helpers bls_fp_.
   Explicit span contracts (g1spec): exec out 128, encode out 128, decode/add/double/set_inf/copy r 144, normalize r 96,
   fp encode64 out 64, fp to_be48 / decode64 out 48. Summarized calls (g1W) carry destination requirements (wreq1). *)






Definition g1_body:=function_body guestFn_pre_bls_g1_add.
Section G1.
Context {F:Type}(H:N)(start:state 64 F).
Hypothesis C:code start=guest_table.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached g1_body start(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.






(* Every reached site of the pre_bls_g1_add run is in a checked activation or inside a summarized call. *)


(* RawRes for the checked activations: every raw (non-ev-slot) store misses the protected frame cells. *)




(* Destination requirements at every reached summarized call (memzero/memcpy/st_be64 ... spans below H). *)


End G1.
End Qz124f.

Module Qz1250.
Import Base Classical.
Import words.
Import finite_map alist.
Import list rich_list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz124f Qz1242 Qz7e Qz5 Qz3 Qz101c Qz1 Qz196 Qz2b7 Qz976 Qz5e5 Qz50b.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma checked_scalar_call_argument {F}(s:state 64 F) f args body ls rt
parameters expected expected_rt i key expr:
code s=guest_table ->entry_call s f args body ls rt ->
FLOOKUP guest_table f=Some(parameters,(expected,expected_rt)) ->
nth_error parameters i=Some(key,One) ->nth_error args i=Some expr ->
exists w,body=expected /\eval s expr=Some(ValWord w) /\
has_word(set_locals ls(dec_clock s))key w.
Proof.
intros Code (vs & Values & Lookup & _) Declaration Param Operand.
unfold lookup_code in Lookup;rewrite Code,Declaration in Lookup.
lazymatch type of Lookup with (if ?check then _ else _)=_ =>
destruct check eqn:Shape in Lookup
end;[injection Lookup as <- <- _|discriminate Lookup].
apply andb_true_iff in Shape as(Distinct & Types).
apply ALL_DISTINCT_NoDup_list in Distinct;apply bool_decide_spec in Types.
destruct(mmap_nth (eval s) args vs i expr Values Operand)as(value & At & Read).
pose proof(rel_nth _ _ _ _ _ Types Param At)as Kind.
destruct(shaped_one value (eq_sym Kind))as(w & ->).
exists w;split;[reflexivity|split;[exact Read|]].
unfold has_word;cbn[set_locals locals].
assert(Width:length(List.map fst parameters)=length vs)by(rewrite length_map;exact(rel_len _ _ Types)).
assert(Name:nth_error(List.map fst parameters)i=Some key)by(rewrite nth_error_map,Param;reflexivity).
rewrite(zip_nth _ _ _ _ _ Distinct Width Name);exact At.
Qed.

Local Lemma constant_copy_size {F}(s:state 64 F)e k:
cn e=Some k ->eval s e=Some(ValWord(n2w k)).
Proof.
unfold cn;destruct(cval e)as[value|]eqn:Compute;cbn[option_map];[|discriminate].
intro Eq;injection Eq as <-.
rewrite n2w_w2n;exact(cval_sound s e value Compute).
Qed.

Local Definition clear_parameters:=[(strlit "dst",One);(strlit "n",One)].
Local Definition copy_parameters:=[(strlit "dst",One);(strlit "src",One);(strlit "n",One)].

Local Example checked_clear_decl:
FLOOKUP guest_table(strlit "memzero")=Some(clear_parameters,(function_body guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.

Local Example checked_copy_decl:
FLOOKUP guest_table(strlit "memcpy")=Some(copy_parameters,(function_body guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem checked_memzero_stores {F}(s:state 64 F) args body ls rt H rs:
code s=guest_table ->entry_call s(strlit "memzero")args body ls rt ->
wreq1(strlit "memzero")args=Some rs ->
(forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->
H+32<dimword 64 ->
forall a,H<=w2n a ->table_writes_separate body(set_locals ls(dec_clock s))a.
Proof.
intros Code Enter Dst Fits Narrow a Beyond.
destruct args as[|dst[|size[|unused more]]];try discriminate Dst.
change(option_map(fun n=>[(dst,n)])(cn size)=Some rs)in Dst.
destruct(cn size)as[n|]eqn:Size;[injection Dst as <-|discriminate].
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] body ls rt _
_ _ 0%nat(strlit "dst")dst Code Enter checked_clear_decl eq_refl eq_refl)
as(base & -> & Addr & Base).
destruct(checked_scalar_call_argument s (strlit "memzero")[dst;size] _ ls rt _
_ _ 1%nat(strlit "n")size Code Enter checked_clear_decl eq_refl eq_refl)
as(count & _ & Actual & Count).
pose proof(constant_copy_size s size n Size)as Expected.
rewrite Expected in Actual;injection Actual as <-.
pose proof(Fits dst n base(or_introl eq_refl)Addr)as Room.
exact(memzero_reached_writes _ base n a Base Count ltac:(lia) ltac:(lia)).
Qed.

Theorem checked_memcpy_stores {F}(s:state 64 F) args body ls rt H rs:
code s=guest_table ->entry_call s(strlit "memcpy")args body ls rt ->
wreq1(strlit "memcpy")args=Some rs ->
(forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->
H+32<dimword 64 ->
forall a,H<=w2n a ->table_writes_separate body(set_locals ls(dec_clock s))a.
Proof.
intros Code Enter Dst Fits Narrow a Beyond.
destruct args as[|dst[|src[|size[|unused more]]]];try discriminate Dst.
change(option_map(fun n=>[(dst,n)])(cn size)=Some rs)in Dst.
destruct(cn size)as[n|]eqn:Size;[injection Dst as <-|discriminate].
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] body ls rt _
_ _ 0%nat(strlit "dst")dst Code Enter checked_copy_decl eq_refl eq_refl)
as(base & -> & Addr & Base).
destruct(checked_scalar_call_argument s (strlit "memcpy")[dst;src;size] _ ls rt _
_ _ 2%nat(strlit "n")size Code Enter checked_copy_decl eq_refl eq_refl)
as(count & _ & Actual & Count).
pose proof(constant_copy_size s size n Size)as Expected.
rewrite Expected in Actual;injection Actual as <-.
pose proof(Fits dst n base(or_introl eq_refl)Addr)as Room.
exact(memcpy_reached_writes _ base n a Base Count ltac:(lia) ltac:(lia)).
Qed.

Local Definition buffer_read_parameters:=
[(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);
(strlit "size",One);(strlit "out",One)].

Local Example checked_buffer_read_decl:
FLOOKUP guest_table(strlit "buffer_read")=
Some(buffer_read_parameters,(function_body guestFn_buffer_read,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem checked_buffer_read_effect {F}(s t:state 64 F) args body ls rt ret H rs:
code s=guest_table ->entry_call s(strlit "buffer_read")args body ls rt ->
wreq1(strlit "buffer_read")args=Some rs ->
(forall e k addr,In(e,k)rs ->eval s e=Some(ValWord addr) ->w2n addr+k<=H) ->
H+32<dimword 64 ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,H<=w2n a ->memory t a=memory s a.
Proof.
intros Code Enter Dst Fits Narrow Run.
destruct args as[|buf[|len[|start[|size[|dst[|extra more]]]]]];try discriminate Dst.
change(option_map(fun n=>[(dst,n)])(cn size)=Some rs)in Dst.
destruct(cn size)as[n|]eqn:Size;[injection Dst as <-|discriminate].
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;dst] body ls rt
_ _ _ 4%nat(strlit "out")dst Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(base & -> & Addr & Base).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;dst] _ ls rt
_ _ _ 3%nat(strlit "size")size Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(count & _ & Actual & Count).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;dst] _ ls rt
_ _ _ 1%nat(strlit "buf_len")len Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(length & _ & _ & Length).
destruct(checked_scalar_call_argument s (strlit "buffer_read")[buf;len;start;size;dst] _ ls rt
_ _ _ 2%nat(strlit "start")start Code Enter checked_buffer_read_decl eq_refl eq_refl)
as(offset & _ & _ & Offset).
pose proof(constant_copy_size s size n Size)as Expected.
rewrite Expected in Actual;injection Actual as <-.
pose proof(Fits dst n base(or_introl eq_refl)Addr)as Room.
assert(Width:w2n(n2w n:word 64)=n).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|lia]. }
destruct(buffer_read_range (set_locals ls(dec_clock s)) t base(n2w n)length offset ret
Code Base Count Length Offset ltac:(rewrite Width;lia) ltac:(rewrite Width;lia) Run)
as(Globals & Outside).
split;[exact Globals|].
intros a Above;change(memory s a)with(memory(set_locals ls(dec_clock s))a).
apply Outside;right;rewrite Width;lia.
Qed.
End Qz1250.

Module Qz1251.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz124b Qz1249 Qz39b Qz89c Qz895 Qz908 Qz90e Qz909 Qz1035 Qz63 Qz8d4 Qz46 Qz162 Qz1037 Qz89f.
Open Scope N_scope.

Import Ast.
Import Qz5 Qz3 Qz1 Qz19d.
Import words.
Import Qz124d Qz124c Qz124b Qza4 Qz3b0 Qz3af Qz54c Qz908.

Definition replay_buffer_words base size:footprint:=
fun a=>base<w2n a+8 /\w2n a<base+size.

Theorem replay_buffer_write {F}(s t:state 64 F)h hp out root sec live kinds base size dst len p r:
witness_path_graph_at s h hp out root sec live kinds ->
replay_buffer_away s h hp root sec live kinds(replay_buffer_words base size) ->
base<=dst ->dst+len<=base+size ->globals t=globals s ->
unchanged_around_bytes s t dst len ->evaluate(p,s)=(r,t) ->
witness_path_graph_at t h hp out root sec live kinds /\
replay_buffer_away t h hp root sec live kinds(replay_buffer_words base size).
Proof.
intros Graph (Nodes & Handle & Slices) Lo Hi Gl Words Run.
assert(Write:writes_within(replay_buffer_words base size)(memory s)(memory t)).
{ intros a Safe;unfold replay_buffer_words in Safe;apply Words;lia. }
assert(Head:forall n,live n ->path_block(kinds n) ->forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n In K off O;apply Write;intro W;refine(Nodes _ _ W);exists n;split;[exact In|].
destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
pose proof(proj1 Blocks n In)as Fit;destruct K as[K|K];rewrite K in Fit|-*;
cbn[trie_block_bytes]in Fit|-*;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(witness_paths_frame_writes s t h hp hp out root sec live kinds p r _ Graph _ (N.le_refl _) _ Run Write Nodes Handle Slices).
+ unfold heap_ptr_at;rewrite Gl;exact(proj1 Graph).
+ now rewrite Gl.
- split;[exact Nodes|split;[exact Handle|]].
intros a(n & key & l & In & K & P & L & A)W;refine(Slices a _ W).
rewrite(Head n In K 32(or_introl eq_refl))in P;rewrite(Head n In K 40(or_intror eq_refl))in L.
exists n,key,l;auto.
Qed.
End Qz1251.

Module Qz1252.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz124b Qz1249 Qz39b Qz89c Qz895 Qz908 Qz90e Qz909 Qz1035 Qz63 Qz8d4 Qz46 Qz162 Qz1037 Qz89f.
Open Scope N_scope.

Import alignment.
Import SourceSemantics Parameters.
Import Qz124a Qz124d Qz124e Qz124c Qz1251 Qz328 Qz436 Qz14f Qz4b Qz19d Qz5 Qz3 Qz1.
Import Ast.
Import Qz337.

Lemma allocated_setter_value {F}(s t:state 64 F)h hp out root sec live kinds bytes val len:
code s=guest_table ->w2n hp<=w2n heap_limit ->aligned 3 hp ->has_word s(strlit "n")bytes ->
witness_path_graph_at s h hp out root sec live kinds ->
evaluate(function_body guestFn_alloc,s)=(Some(panSem.Return val),t) ->
w2n len<=w2n bytes ->setter_value (heap_next hp bytes) h kinds live hp len.
Proof.
intros C Lim Al Narg Graph Run Size.
destruct(heap_alloc_return s t bytes val C Narg Run)as(base & P & Grow & Max & R & Mem & G).
destruct Graph as(Hp & Hash & Room & Low & Above & _ & Blocks & _).
unfold heap_ptr_at in Hp;rewrite Hp in P;injection P as <-;specialize(Grow Lim).
pose proof(N.le_max_l (w2n sponge_frontier)(w2n out+40))as Floor;fold(key_workspace_end out)in Floor.
assert(Ba:byte_align hp=hp)by(change(align 3 hp=hp);exact(proj1(bool_decide_spec _)Al)).
split.
- split;[assert(w2n heap_limit<=heapEnd)by(vm_compute;discriminate);lia|].
intros Pos;pose proof(positive_length _ Pos)as Nonempty;rewrite Ba;split.
+ apply heap_word_access;[change sourceBase with 2701131776;change(w2n sponge_frontier)with 2701132496 in Floor;lia|change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Max;lia|exact Al].
+ split;[lia|split].
* apply value_end_le;[lia|]. assert(A:aligned 3(heap_next hp bytes))by(apply aligned_align);apply aligned_w2n in A;exact A.
* intros n In;right;exact(proj1 Blocks n In).
- intros Pos;right;rewrite Ba;lia.
Qed.
End Qz1252.

Module Qz1253.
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
Import Qz1 Qze6 Qz1245 Qz2ff Qz60 Qz51 Qz5.

Open Scope N_scope.
Local Opaque evaluate.

Definition account_balance_scan_guard:exp 64:=
Cmp Lower(Var Local(strlit "z"))(Const(n2w 32)).

Definition account_balance_scan_body:prog 64:=
Seq(If(Cmp NotEqual
(LoadByte(Op Add[Var Global(strlit "mpt_hash_scratch");Var Local(strlit "z")]))
(Const(n2w 0)))panLang.Break Skip)
(Assign Local(strlit "z")(Op Add[Var Local(strlit "z");Const(n2w 1)])).

Definition account_balance_scan:=While account_balance_scan_guard account_balance_scan_body.

Local Lemma account_balance_scan_branch {F}(s t:state 64 F) r:
evaluate(account_balance_scan_body,s)=(r,t) ->
(r=Some panSem.Break /\ t=s) \/
evaluate(Assign Local(strlit "z")(Op Add[Var Local(strlit "z");Const(n2w 1)]),s)=(r,t) \/
(r=Some Error /\ t=s).
Proof.
unfold account_balance_scan_body;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body].
lazymatch goal with |-context[eval s ?e]=>destruct(eval s e)as[[[w]| |]|]end;
try solve[intros[= <- <-];right;right;split;reflexivity].
destruct(negb _).
- rewrite(evaluate_eqn panLang.Break);cbn[evaluate_body];intros[= <- <-];left;split;reflexivity.
- rewrite(evaluate_eqn Skip);cbn[evaluate_body];intro Run;right;left;exact Run.
Qed.

Theorem account_balance_scan_returns {F}(s t:state 64 F) z:
z<=32 ->has_word s(strlit "z")(n2w z) ->
evaluate(account_balance_scan,s)=(None,t) ->
exists last,last<=32 /\has_word t(strlit "z")(n2w last) /\memory_globals t=memory_globals s.
Proof.
remember(clock s)as fuel;revert s Heqfuel z.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> z Limit Z Run.
unfold account_balance_scan at 1 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s account_balance_scan_guard)as[[[w]| |]|]eqn:Guard;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as <-;exists z;auto].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(lower_true s _ _ w Guard Nz)as(left & right & X & Y & Less).
change(eval s(Var Local(strlit "z"))=Some(ValWord(n2w z)))in Z.
rewrite Z in X;injection X as <-.
change(Some(ValWord(n2w 32))=Some(ValWord right))in Y;injection Y as <-.
rewrite !w2n_n2w,!N.mod_small in Less by(change(dimword 64)with 18446744073709551616;lia).
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
destruct(evaluate(account_balance_scan_body,dec_clock s))as[r u]eqn:Step in Run.
destruct(account_balance_scan_branch _ _ _ Step)as[(-> & ->)|[Assign|(-> & ->)]].
- injection Run as <-;exists z;split;[exact Limit|exact(conj Z eq_refl)].
- destruct r as[res|];[destruct res;try discriminate Run|].
all:try solve[rewrite evaluate_eqn in Assign;cbn[evaluate_body]in Assign;
destruct(eval _ _ )in Assign;try discriminate Assign;destruct(is_valid_value _ _ _ _)in Assign;discriminate Assign].
destruct(assignment_state _ _ _ _ Assign)as(value & Value & ->).
change(has_word(dec_clock s)(strlit "z")(n2w z))in Z.
cbn[eval OPT_MMAP]in Value;rewrite Z in Value.
change(Some(ValWord((n2w z+(n2w 1+n2w 0))%w))=Some value)in Value.
rewrite(proj1 WORD_ADD_0),word_add_n2w in Value;injection Value as <-.
lazymatch type of Run with evaluate(_,?next)=_=>set(u:=next)in * end.
assert(Hnext:has_word u(strlit "z")(n2w(z+1))).
{ unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Time:clock u<clock s)by(unfold u;cbn[set_var set_locals dec_clock set_clock clock];lia).
exact(IH(clock u)Time u eq_refl(z+1)ltac:(lia)Hnext Run).
- discriminate Run.
Qed.

Lemma account_balance_scan_no_return {F}(s t:state 64 F)ret:
evaluate(account_balance_scan,s)<>(Some(panSem.Return ret),t).
Proof.
unfold account_balance_scan.
refine((@while_return_spec F (fun _=>False) account_balance_scan_guard account_balance_scan_body _)s t ret).
intros src dst value Run.
destruct(account_balance_scan_branch _ _ _ Run)as[(Impossible & _)|[Assign|(Impossible & _)]];try discriminate Impossible.
rewrite evaluate_eqn in Assign;cbn[evaluate_body]in Assign.
destruct(eval _ _)in Assign;try discriminate Assign.
destruct(is_valid_value _ _ _ _)in Assign;discriminate Assign.
Qed.
End Qz1253.

Module Qz1254.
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
Import Qz1a4 Qz2a0 Qz1250 Qz3 Qz1 Qz3e Qza4 Qz3c Qz60 Qz7e Qz3ac Qz5 Qz3b0.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition loc x:=Var Local(strlit x):exp 64.

Definition account_field_destination:=Op Add[loc "out";loc "off"].

Definition account_field_advance key:=Assign Local(strlit "off")(Op Add[loc "off";Var Local key]).

Lemma account_local_add {F}(s:state 64 F)x y (a b:word 64):
has_word s x a ->has_word s y b ->
eval s(Op Add[Var Local x;Var Local y])=Some(ValWord(a+b)%w).
Proof.
intros X Y;cbn[eval OPT_MMAP];rewrite X,Y.
change(Some(ValWord(a+(b+n2w 0))%w)=Some(ValWord(a+b)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Lemma returning_field_binding {F} key f args tail(s t:state 64 F)ret:
evaluate(DecCall key One f args tail,s)=(Some(panSem.Return ret),t) ->
exists body ls rt value mid last,entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),mid) /\
evaluate(tail,set_var key value(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\
t=leave_local s last key.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_ && _)%bool;[|discriminate].
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
exists b,ls,rt,v,z,last;split;[exists vs;auto|auto].
Qed.

Local Definition word_decl:=[(strlit "dst",One);(strlit "w",One)].
Local Definition string_decl:=[(strlit "dst",One);(strlit "src",One);(strlit "n",One)].

Local Example account_field_code:
FLOOKUP guest_table(strlit "rlp_encode_word")=Some(word_decl,(function_body guestFn_rlp_encode_word,One)) /\
FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some(string_decl,(function_body guestFn_rlp_encode_bytes,One)).
Proof. vm_compute;split;reflexivity. Qed.

Definition account_field_effect {F}(s:state 64 F) f args (dst:word 64) (width:N):Prop:=
forall body ls rt ret t,entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
exists n,1<=n<=width /\ret=ValWord(n2w n) /\writes_in s t (w2n dst)n.

Lemma account_nonce_effect {F}(s:state 64 F) dst src:
code s=guest_table ->eval s account_field_destination=Some(ValWord dst) ->
w2n dst+9<=dimword 64 ->
account_field_effect s(strlit "rlp_encode_word")[account_field_destination;src]dst 9.
Proof.
intros Code Destination Fit body ls rt ret t Enter Run.
destruct(checked_scalar_call_argument s(strlit "rlp_encode_word")[account_field_destination;src]
body ls rt _ _ _ 0%nat(strlit "dst")account_field_destination Code Enter(proj1 account_field_code)eq_refl eq_refl)
as(out & -> & Eval & Out).
rewrite Destination in Eval;injection Eval as <-.
destruct(checked_scalar_call_argument s(strlit "rlp_encode_word")[account_field_destination;src]
_ ls rt _ _ _ 1%nat(strlit "w")src Code Enter(proj1 account_field_code)eq_refl eq_refl)
as(nonce & _ & _ & Nonce).
exact(rlp_word_output_range (set_locals ls(dec_clock s)) t dst nonce ret Code Out Nonce Fit Run).
Qed.

Lemma account_bytes_effect {F}(s:state 64 F) dst src len maxlen:
code s=guest_table ->eval s account_field_destination=Some(ValWord dst) ->
(forall n,eval s len=Some(ValWord n) ->w2n n<=maxlen) ->
maxlen<=55 ->w2n dst+56<=dimword 64 ->
account_field_effect s(strlit "rlp_encode_bytes")[account_field_destination;src;len]dst(1+maxlen).
Proof.
intros Code Destination Length Max Fit body ls rt ret t Enter Run.
destruct(checked_scalar_call_argument s(strlit "rlp_encode_bytes")[account_field_destination;src;len]
body ls rt _ _ _ 0%nat(strlit "dst")account_field_destination Code Enter(proj2 account_field_code)eq_refl eq_refl)
as(out & -> & Eval & Out).
rewrite Destination in Eval;injection Eval as <-.
destruct(checked_scalar_call_argument s(strlit "rlp_encode_bytes")[account_field_destination;src;len]
_ ls rt _ _ _ 2%nat(strlit "n")len Code Enter(proj2 account_field_code)eq_refl eq_refl)
as(count & _ & Count & Size).
pose proof(Length count Count)as Small.
destruct(short_bytes_output (set_locals ls(dec_clock s)) t dst count ret Code Out Size ltac:(lia) Fit Run)
as(n & Width & Value & Globals & Writes).
exists n;split;[lia|exact(conj Value(conj Globals Writes))].
Qed.

Lemma account_field_appended {F}(s t:state 64 F) f args dst out off width key tail ret:
code s=guest_table ->has_word s(strlit "out")out ->has_word s(strlit "off")(n2w off) ->
key<>strlit "out" ->key<>strlit "off" ->
w2n dst=w2n out+off ->account_field_effect s f args dst width ->
evaluate(DecCall key One f args(Seq(account_field_advance key)tail),s)=(Some(panSem.Return ret),t) ->
exists u last n,1<=n<=width /\code u=guest_table /\
has_word u(strlit "out")out /\has_word u(strlit "off")(n2w(off+n)) /\
(forall x,x<>strlit "off" ->x<>key ->FLOOKUP(locals u)x=FLOOKUP(locals s)x) /\
writes_in s u (w2n out) (off+n) /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\
globals t=globals last /\memory t=memory last.
Proof.
intros Code Out Off KeyOut KeyOff Destination Effect Run.
destruct(returning_field_binding _ _ _ _ _ _ _ Run)as(body & ls & rt & value & mid & last & Enter & Body & Rest & ->).
destruct(Effect body ls rt value mid Enter Body)as(n & Size & -> & Globals & Writes).
lazymatch type of Rest with evaluate(_,?ready)=_=>set(z:=ready)in * end.
destruct(returning_sequence (account_field_advance key) tail z last ret eq_refl Rest)as(u & Advance & Tail).
destruct(assignment_state _ _ _ _ Advance)as(new & Value & ->).
assert(Old:has_word z(strlit "off")(n2w off)).
{ unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Width:has_word z key(n2w n)).
{ unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
change(eval z(Op Add[Var Local(strlit "off");Var Local key])=Some new)in Value.
rewrite(account_local_add z _ _ _ _ Old Width),word_add_n2w in Value;injection Value as <-.
set(u:=set_var(strlit "off")(ValWord(n2w(off+n)))z)in *.
assert(Keep:forall x,x<>strlit "off" ->x<>key ->FLOOKUP(locals u)x=FLOOKUP(locals s)x).
{ intros x A B;unfold u,z;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat destruct(decide _);congruence. }
exists u,last,n;split;[exact Size|].
split;[unfold u,z;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Body);exact Code|].
split;[unfold has_word;rewrite Keep;[exact Out|discriminate|congruence]|].
split;[unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[exact Keep|split;[|exact(conj Tail(conj eq_refl eq_refl))]].
split;[exact Globals|].
intros a Around;change(memory mid a=memory s a);apply Writes;rewrite Destination;lia.
Qed.
End Qz1254.

Module Qz1255.
Import Base Classical.
Import words.
Import lemmas.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Qz1254 Qz1a4 Qz1 Qz46 Qza4 Qz5.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition loc x:=Var Local(strlit x):exp 64.

Definition account_header_suffix:prog 64:=
Seq(StoreByte(loc "out")(Const(n2w 248)))
(Seq(StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)]))
(panLang.Return(loc "off"))).

Definition account_bytes key src len tail:prog 64:=
DecCall(strlit key)One(strlit "rlp_encode_bytes")[account_field_destination;src;len]
(Seq(account_field_advance(strlit key))tail).

Definition account_code_field:=account_bytes "wc" (loc "code_hash")(Const(n2w 32))account_header_suffix.
Definition account_storage_field:=account_bytes "wsl" (loc "storage_root")(Const(n2w 32))account_code_field.
Definition account_balance_length:=Op Sub[Const(n2w 32);loc "z"].
Definition account_balance_field:=account_bytes "wb"
(Op Add[Var Global(strlit "mpt_hash_scratch");loc "z"])account_balance_length account_storage_field.

Local Lemma resize_account_frame {F}(s t:state 64 F) out n m:
n<=m ->writes_in s t out n ->writes_in s t out m.
Proof. intros Fits(G & W);split;[exact G|intros a Around;apply W;lia]. Qed.

Local Lemma close_account_frame {F}(s u last t:state 64 F)out used:
used<=110 ->writes_in s u out used ->writes_in u last out 110 ->
globals t=globals last ->memory t=memory last ->writes_in s t out 110.
Proof.
intros Fits W Tail Globals Memory.
destruct(writes_in_trans _ _ _ _ _ (resize_account_frame s u _ _ _ Fits W)Tail)as(G & M).
split;[congruence|intros a Around;rewrite Memory;exact(M a Around)].
Qed.

Local Lemma account_header_suffix_writes {F}(s t:state 64 F) out ret:
has_word s(strlit "out")out ->w2n out+110<=dimword 64 ->
evaluate(account_header_suffix,s)=(Some(panSem.Return ret),t) ->
writes_in s t (w2n out)110.
Proof.
unfold account_header_suffix;intros Out Fit Run.
refine(byte_then_return s t (strlit "out")0 out _ _ _ ret (w2n out)110 eq_refl Out
ltac:(lia)ltac:(lia)_ Run).
intros u U Tail.
refine(byte_then_return u t (strlit "out")1 out _ _ _ ret (w2n out)110 eq_refl U
ltac:(lia)ltac:(lia)_ Tail).
intros z _ End;exact(return_writes_in z t _ ret _ _ End).
Qed.

Local Lemma account_bytes_appended {F}(s t:state 64 F) out off key src len tail ret:
code s=guest_table ->has_word s(strlit "out")out ->has_word s(strlit "off")(n2w off) ->
strlit key<>strlit "out" ->strlit key<>strlit "off" ->
w2n out+off+56<=dimword 64 ->
(forall n,eval s len=Some(ValWord n) ->w2n n<=32) ->
evaluate(account_bytes key src len tail,s)=(Some(panSem.Return ret),t) ->
exists u last n,1<=n<=33 /\code u=guest_table /\
has_word u(strlit "out")out /\has_word u(strlit "off")(n2w(off+n)) /\
writes_in s u (w2n out)(off+n) /\
evaluate(tail,u)=(Some(panSem.Return ret),last) /\
globals t=globals last /\memory t=memory last.
Proof.
intros Code Out Off KeyOut KeyOff Room Length Run.
set(dst:=(out+n2w off)%w).
assert(Place:w2n dst=w2n out+off)by(unfold dst;apply frame_slot_offset;lia).
pose proof(account_local_add s _ _ _ _ Out Off)as Dst.
change(eval s account_field_destination=Some(ValWord dst))in Dst.
pose proof(account_bytes_effect s dst src len 32 Code Dst Length ltac:(lia)ltac:(lia))as Effect.
destruct(account_field_appended s t _ _ dst out off 33 _ tail ret Code Out Off KeyOut KeyOff Place Effect Run)
as(u & last & n & Bound & Cu & Ou & Fu & _ & Writes & Tail & G & M).
exists u,last,n;auto 10.
Qed.

Local Lemma account_word32_literal {F}(s:state 64 F)n:
eval s(Const(n2w 32))=Some(ValWord n) ->w2n n<=32.
Proof. intros[= <-];change(32<=32);lia. Qed.

Local Lemma account_balance_length_bound {F}(s:state 64 F) z n:
z<=32 ->has_word s(strlit "z")(n2w z) ->
eval s account_balance_length=Some(ValWord n) ->w2n n<=32.
Proof.
intros Small Z Run;cbn[account_balance_length loc eval OPT_MMAP]in Run;rewrite Z in Run.
change(Some(ValWord((n2w 32-n2w z)%w))=Some(ValWord n))in Run.
pose proof(f_equal (fun v=>match v with Some(Val(Word p))=>p|_=>n2w 0 end)Run)as Equal.
change((n2w 32-n2w z)%w=n)in Equal.
rewrite <-(@n2w_sub 64 32 z Small)in Equal.
rewrite <-Equal.
assert(Fit:32-z<dimword 64)by(change(32-z<18446744073709551616);lia).
assert(Value:w2n(n2w(32-z):word 64)=32-z)by(rewrite w2n_n2w;apply N.mod_small;exact Fit).
rewrite Value;lia.
Qed.

Import Qz8c Qza3 Qz93e Qz3ac.
Local Lemma account_header_suffix_length {F}(s t:state 64 F) off ret:
has_word s(strlit "off")(n2w off) ->evaluate(account_header_suffix,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w off).
Proof.
intros Off Run.
destruct(seq_return_after (StoreByte(loc "out")(Const(n2w 248))) _ s t ret (fun a b v R=>byte_assign_exit (StoreByte(loc "out")(Const(n2w 248))) eq_refl a b _ R) Run)as(u & First & Rest).
destruct(seq_return_after (StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)])) _ u t ret (fun a b v R=>byte_assign_exit (StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)])) eq_refl a b _ R) Rest)as(v & Second & End).
assert(V:eval v(loc "off")=Some(ValWord(n2w off))).
2:{ exact(proj1(encoding_return v t _ (n2w off) ret V End)). }
change(has_word v(strlit "off")(n2w off));unfold has_word.
pose proof(keeps_local_sound(strlit "off")((StoreByte(Op Add[loc "out";Const(n2w 1)])(Op Sub[loc "off";Const(n2w 2)])),u) eq_refl None v Second(or_introl eq_refl))as K2.
pose proof(keeps_local_sound(strlit "off")((StoreByte(loc "out")(Const(n2w 248))),s) eq_refl None u First(or_introl eq_refl))as K1;exact(eq_trans K2(eq_trans K1 Off)).
Qed.

Theorem account_string_fields_result {F}(s t:state 64 F) out off z ret:
code s=guest_table ->w2n out+134<=dimword 64 ->
off<=11 ->z<=32 ->has_word s(strlit "z")(n2w z) ->
has_word s(strlit "out")out ->has_word s(strlit "off")(n2w off) ->
evaluate(account_balance_field,s)=(Some(panSem.Return ret),t) ->
writes_in s t (w2n out)110 /\exists n,1<=n<=110 /\ret=ValWord(n2w n).
Proof.
intros Code Room Off Z Balance Out Cursor Run.
destruct(account_bytes_appended s t out off "wb" _ _ account_storage_field ret
Code Out Cursor ltac:(discriminate)ltac:(discriminate)ltac:(lia)
(fun n=>account_balance_length_bound s z n Z Balance)Run)
as(b & tb & nb & NB & Cb & Ob & Fb & Wb & Rb & Gb & Mb).
destruct(account_bytes_appended b tb out (off+nb) "wsl" _ _ account_code_field ret
Cb Ob Fb ltac:(discriminate)ltac:(discriminate)ltac:(lia)(account_word32_literal b)Rb)
as(r & tr & nr & NR & Cr & Or & Fr & Wr & Rr & Gr & Mr).
destruct(account_bytes_appended r tr out (off+nb+nr) "wc" _ _ account_header_suffix ret
Cr Or Fr ltac:(discriminate)ltac:(discriminate)ltac:(lia)(account_word32_literal r)Rr)
as(c & tc & nc & NC & Cc & Oc & Fc & Wc & Rc & Gc & Mc).
split.
2:{ exists(off+nb+nr+nc);split;[lia|exact(account_header_suffix_length c tc _ ret Fc Rc)]. }
refine(close_account_frame s b tb t (w2n out)(off+nb) ltac:(lia)Wb _ Gb Mb).
refine(close_account_frame b r tr tb (w2n out)(off+nb+nr) ltac:(lia)Wr _ Gr Mr).
refine(close_account_frame r c tc tr (w2n out)(off+nb+nr+nc) ltac:(lia)Wc _ Gc Mc).
exact(account_header_suffix_writes c tc out ret Oc ltac:(lia)Rc).
Qed.
End Qz1255.

Module Qz1256.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1253 Qz1254 Qz1255 Qz1a4 Qz2a0 Qz1250 Qz3 Qz1 Qzfb8 Qz46 Qz7f Qz93e Qza4 Qz7e Qz5 Qz49 Qz8c.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition hash_key:=strlit "mpt_hash_scratch".

Local Definition balance_lane_address off:exp 64:=
if off=?0 then Var Global hash_key else gas_addr hash_key off.
Local Definition balance_lane lane off:prog 64:=
Call(Some(None,None))(strlit "st_be64")[balance_lane_address off;RField lane(loc "balance")].
Local Definition balance_lanes:=[(3,0);(2,8);(1,16);(0,24)].
Local Definition write_balance fields tail:prog 64:=
List.fold_right(fun '(lane,off) rest=>Seq(balance_lane lane off)rest)tail fields.

Local Definition scanned_balance:prog 64:=
Dec(strlit "z")One(Const(n2w 0))(Seq account_balance_scan account_balance_field).

Local Definition account_encoder:prog 64:=
Dec(strlit "off")One(Const(n2w 2))
(DecCall(strlit "w")One(strlit "rlp_encode_word")[account_field_destination;loc "nonce"]
(Seq(account_field_advance(strlit "w"))(write_balance balance_lanes scanned_balance))).

Local Example account_encoder_checked:
function_body guestFn_encode_account=account_encoder.
Proof. vm_compute;reflexivity. Qed.

Local Lemma balance_lane_address_eval {F}(s:state 64 F) hash off:
FLOOKUP(globals s)hash_key=Some(ValWord hash) ->
eval s(balance_lane_address off)=Some(ValWord(hash+n2w off)%w).
Proof.
intro Hash;unfold balance_lane_address;destruct(N.eqb_spec off 0)as[->|Nonzero].
- rewrite(proj1 WORD_ADD_0);exact Hash.
- exact(gas_address_eval s hash_key hash off Hash).
Qed.

Local Example balance_st_be64_decl:
FLOOKUP guest_table(strlit "st_be64")=
Some([(strlit "p",One);(strlit "v",One)],(function_body guestFn_st_be64,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma balance_lanes_write {F}(s t:state 64 F) fields tail hash ret:
Forall(fun field=>snd field+8<=32)fields ->
code s=guest_table ->FLOOKUP(globals s)hash_key=Some(ValWord hash) ->
w2n hash+32<=dimword 64 ->
evaluate(write_balance fields tail,s)=(Some(panSem.Return ret),t) ->
exists u,code u=guest_table /\locals u=locals s /\writes_in s u (w2n hash)32 /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Layout;revert s;induction Layout as[|[lane off] fields Off Layout IH].
- intros s Code Hash Fit Run;exists s;repeat split;try assumption;intros;reflexivity.
- intros s Code Hash Fit Run;cbn[write_balance List.fold_right balance_lane]in Run;cbn[snd]in Off.
assert(Address:w2n(hash+n2w off)%w=w2n hash+off)by(apply frame_slot_offset;lia).
destruct(call_store_range _ _ s t _ _ _ ret (hash+n2w off)%w (w2n hash)32 balance_st_be64_decl Code
(balance_lane_address_eval s hash off Hash)
(fun a b value C H R=>st_be64_writes a b (hash+n2w off)%w value (w2n hash)32 C H
ltac:(lia)ltac:(lia)ltac:(lia)R) Run)as(u & Local & CodeU & Prefix & Rest).
assert(HashU:FLOOKUP(globals u)hash_key=Some(ValWord hash))by(rewrite(proj1 Prefix);exact Hash).
destruct(IH u CodeU HashU Fit Rest)as(next & CodeN & LocalN & Suffix & End).
exists next;split;[exact CodeN|split;[congruence|split;[|exact End]]].
exact(writes_in_trans _ _ _ _ _ Prefix Suffix).
Qed.

Local Lemma scanned_balance_writes {F}(s t:state 64 F) out off ret:
code s=guest_table ->w2n out+134<=dimword 64 ->
off<=11 ->has_word s(strlit "out")out ->has_word s(strlit "off")(n2w off) ->
evaluate(scanned_balance,s)=(Some(panSem.Return ret),t) ->writes_in s t (w2n out)110 /\exists n,1<=n<=110 /\ret=ValWord(n2w n).
Proof.
intros Code Room Off Out Cursor Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(value & last & [= <-] & Body & ->).
set(z:=set_var(strlit "z")(ValWord(n2w 0))s)in *.
destruct(seq_return_after account_balance_scan account_balance_field z last ret
account_balance_scan_no_return Body)as(u & Scan & Tail).
assert(Zero:has_word z(strlit "z")(n2w 0)).
{ unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(account_balance_scan_returns z u 0 ltac:(lia) Zero Scan)as(n & Small & Count & Data).
assert(OutU:has_word u(strlit "out")out).
{ unfold has_word;rewrite(keeps_local_sound(strlit "out")(account_balance_scan,z)eq_refl None u Scan(or_introl eq_refl)).
unfold z;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;exact Out. }
assert(OffU:has_word u(strlit "off")(n2w off)).
{ unfold has_word;rewrite(keeps_local_sound(strlit "off")(account_balance_scan,z)eq_refl None u Scan(or_introl eq_refl)).
unfold z;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;exact Cursor. }
assert(CodeU:code u=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Scan);exact Code).
destruct(account_string_fields_result u last out off n ret CodeU Room Off Small Count OutU OffU Tail)as((G & W) & Width).
assert(Gu:globals u=globals s)by exact(f_equal snd Data).
split;[|exact Width].
split;[change(globals last=globals s);rewrite G,Gu;reflexivity|].
intros a Around;change(memory last a=memory s a);rewrite W by exact Around.
exact(f_equal(fun m=>m a)(f_equal fst Data)).
Qed.

Definition account_encoder_frame {F}(s t:state 64 F)(out scratch:word 64):=
globals t=globals s /\
forall a,
(w2n a+8<=w2n out \/w2n out+110<=w2n a) ->
(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->
memory t a=memory s a.

Theorem returning_account_encoder_result {F}(s t:state 64 F) out ret:
code s=guest_table ->has_word s(strlit "out")out ->w2n out+134<=dimword 64 ->
(forall scratch,FLOOKUP(globals s)hash_key=Some(ValWord scratch) ->w2n scratch+32<=dimword 64) ->
evaluate(function_body guestFn_encode_account,s)=(Some(panSem.Return ret),t) ->
exists scratch,FLOOKUP(globals s)hash_key=Some(ValWord scratch) /\account_encoder_frame s t out scratch /\exists n,1<=n<=110 /\ret=ValWord(n2w n).
Proof.
intros Code Out Room ScratchFits Run;rewrite account_encoder_checked in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(value & last & [= <-] & Body & ->).
set(z:=set_var(strlit "off")(ValWord(n2w 2))s)in *.
assert(Off:has_word z(strlit "off")(n2w 2)).
{ unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(OutZ:has_word z(strlit "out")out).
{ unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
set(dst:=(out+n2w 2)%w).
assert(Destination:w2n dst=w2n out+2)by(unfold dst;apply frame_slot_offset;lia).
pose proof(account_local_add z _ _ _ _ OutZ Off)as Address.
change(eval z account_field_destination=Some(ValWord dst))in Address.
pose proof(account_nonce_effect z dst (loc "nonce") Code Address ltac:(lia))as Nonce.
destruct(account_field_appended z last _ _ dst out 2 9 (strlit "w") _ ret
Code OutZ Off ltac:(discriminate)ltac:(discriminate)Destination Nonce Body)
as(a & fin & n & N & Ca & Oa & Fa & _ & (Ga & Wa) & Words & Gl & Ml).
assert(First:evaluate(Seq(balance_lane 3 0)(write_balance(List.tl balance_lanes)scanned_balance),a)=
(Some(panSem.Return ret),fin))by exact Words.
destruct(returning_sequence (balance_lane 3 0) _ a fin ret eq_refl First)as(after & Call & _).
destruct(call_none _ _ _ _ Call)as(body & ls & rt & value & last_call & Enter & _ & _).
destruct(checked_scalar_call_argument a (strlit "st_be64") _ body ls rt _ _ _
0%nat(strlit "p")(Var Global hash_key)Ca Enter balance_st_be64_decl eq_refl eq_refl)
as(scratch & _ & Ha & _).
change(FLOOKUP(globals a)hash_key=Some(ValWord scratch))in Ha.
assert(Hash:FLOOKUP(globals s)hash_key=Some(ValWord scratch))by(rewrite Ga in Ha;exact Ha).
pose proof(ScratchFits scratch Hash)as Fit.
destruct(balance_lanes_write a fin balance_lanes scanned_balance scratch ret
ltac:(repeat constructor;cbn;lia)Ca Ha Fit Words)
as(b & Cb & Lb & (Gb & Wb) & Scan).
assert(Ob:has_word b(strlit "out")out)by(unfold has_word;rewrite Lb;exact Oa).
assert(Fb:has_word b(strlit "off")(n2w(2+n)))by(unfold has_word;rewrite Lb;exact Fa).
destruct(scanned_balance_writes b fin out (2+n) ret Cb Room ltac:(lia) Ob Fb Scan)as((Gf & Wf) & Width).
exists scratch;split;[exact Hash|split;[|exact Width]].
split;[change(globals last=globals s);rewrite Gl,Gf,Gb,Ga;reflexivity|].
intros cell Output Scratch;change(memory last cell=memory s cell).
rewrite Ml,Wf by exact Output;rewrite Wb by exact Scratch;apply Wa;lia.
Qed.

Theorem returning_account_encoder_frame {F}(s t:state 64 F) out ret:
code s=guest_table ->has_word s(strlit "out")out ->w2n out+134<=dimword 64 ->
(forall scratch,FLOOKUP(globals s)hash_key=Some(ValWord scratch) ->w2n scratch+32<=dimword 64) ->
evaluate(function_body guestFn_encode_account,s)=(Some(panSem.Return ret),t) ->
exists scratch,FLOOKUP(globals s)hash_key=Some(ValWord scratch) /\account_encoder_frame s t out scratch.
Proof.
intros Code Out Room ScratchFits Run.
destruct(returning_account_encoder_result s t out ret Code Out Room ScratchFits Run)as(scratch & H & Frame & _).
exists scratch;auto.
Qed.
End Qz1256.

Module Qz1257.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzc55 Qz9b Qzc52 Qz99 Qzc4d Qzc3f Qz46 Qz3 Qzb4 Qz1 Qz1b Qz61 Qz5f Qz4b Qz17 Qz65 Qz8d4 Qz89a Qzc01 Qz39b.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz61 Qzc3f Qz46 Qz7f Qz60 Qz8d4 Qz89a Qzc01 Qz39b Qz1 Qz1b.
Import Qzc4d Qz98 Qz3a Qzc52 Qz99 Qzc56.
Theorem finish_fields_len {F}(s t:state 64 F) key (node top:word 64):
has_word s key node ->has_word s top_key top ->(top+n2w 56)%w<>(node+n2w 8)%w ->
evaluate(finish_node_fields key,s)=(None,t) ->
memory t(node+n2w 16)%w=memory s(top+n2w 56)%w.
Proof.
intros Node Top Apart Run.
unfold finish_node_fields in Run.
destruct(seq_done _ _ _ _ Run)as(u & PutPtr & Rest).
destruct(seq_done _ _ _ _ Rest)as(v & PutLen & Tail).
destruct(copy_frame_field_effect key 8 48 s u node top Node Top PutPtr)
as(Lu & Gu & _ & KeepU).
assert(Nu:has_word u key node)by(unfold has_word;rewrite Lu;exact Node).
assert(Tu:has_word u top_key top)by(unfold has_word;rewrite Lu;exact Top).
destruct(copy_frame_field_effect key 16 56 u v node top Nu Tu PutLen)
as(_ & Gv & Len & KeepV).
unfold finish_witness_node,restore_slot in Tail.
destruct(seq_done _ _ _ _ Tail)as(last & SetTop & SetResult).
destruct(assignment_state _ _ _ _ SetTop)as(next & _ & ->).
destruct(assignment_state _ _ _ _ SetResult)as(result & _ & ->).
change(memory v(node+n2w 16)%w=memory s(top+n2w 56)%w);rewrite Len,KeepU;[reflexivity|exact Apart].
Qed.
Local Lemma branch_fields_suffix:
exists guard,branch_payload_finish=
Seq(If guard (Call (Some(None,None))(strlit "mpt_fail")[Const(n2w 9)]) Skip)
(finish_node_fields branch_node_key).
Proof. eexists;reflexivity. Qed.

Theorem last_branch_len {F}(s t:state 64 F) hp fp sp arr branch top lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr2")arr ->bounded_descriptors s arr 17 lo hi ->hi<dimword 64 ->
has_word s branch_node_key branch ->has_word s top_key top ->
live branch ->kinds branch=branch_block ->
witness_forest s hp lo hi kinds live ->
evaluate(branch_value_scope,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
(forall prev,w2n sp<=w2n top ->memory s top=panSem.Word prev ->has_word t top_key prev) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
a<>(branch+n2w 8)%w ->a<>(branch+n2w 16)%w ->
a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->memory t a=memory s a) /\
(w2n sp<=w2n top ->w2n top+88<=dimword 64 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w).
Proof.
intros M Arena Order Arr Rows Hi Br Top Live Kind (Layout & Graph & Values) Run.
assert(Room:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Size;rewrite Kind in Size;exact Size. }
assert(Floor:w2n hp<=w2n fp).
{ destruct Order as(_ & Low & High & _);change(w2n heap_limit)with scratchStart in Low;lia. }
assert(Span:trie_witness_span lo hi 160
(theWord(memory s(branch+n2w 160)%w))(theWord(memory s(branch+n2w 168)%w))).
{ exact(Values branch 160 Live ltac:(rewrite Kind;reflexivity)). }
destruct(decoded_witness_branch_value s t hp fp sp arr branch lo hi M Arena Order
Arr Rows Hi Br ltac:(lia) Span Run)
as(written & last & Value & Node & Code & Finish & Mem & Leave & Locals & Keep).
assert(New:witness_forest written hp lo hi kinds live).
{ split;[exact Layout|].
refine(witness_branch_writes_value(memory s)(memory written)(w2n hp)kinds live
branch lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live Kind Graph Values Value _).
intros a Fit P L;apply Keep;[left;lia|exact P|exact L]. }
destruct branch_fields_suffix as(guard & Suffix);rewrite Suffix in Finish.
destruct(seq_done _ _ _ _ Finish)as(u & Valid & End).
pose proof(mpt_fail_guard _ _ written u Code Valid)as ->.
assert(T:has_word written top_key top)by exact(Locals top_key top ltac:(discriminate) ltac:(discriminate) Top).
destruct(finish_witness_fields_keep_forest written last branch_node_key hp branch top lo hi
kinds live Node T Live New End)as(Forest & _ & Fields).
split;[unfold witness_forest;rewrite Mem;exact Forest|].
split;[|split].
- intros prev Low Link.
assert(Space:w2n branch+176<=w2n sp).
{ destruct Order as(_ & Heap & Fp & Sp & _);lia. }
assert(LinkW:memory written top=panSem.Word prev).
{ rewrite Keep;[exact Link|now right| |].
all:intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt sp);lia);lia. }
apply Leave;[discriminate|discriminate|].
exact(proj1(finished_frame_footprint branch_node_key written last top branch prev (w2n sp)
Node T LinkW ltac:(lia) Low End)).
- intros a Position P L V N;rewrite Mem,Fields by assumption.
apply Keep;[destruct Position;[left;lia|now right]|exact V|exact N].
- intros Low High.
assert(Space:w2n branch+176<=w2n sp)by(destruct Order as(_ & Heap & Fp & Sp & _);lia).
assert(A56:w2n(top+n2w 56)%w=w2n top+56)by(apply frame_slot_offset;lia).
rewrite Mem,(finish_fields_len written last branch_node_key branch top Node T).
+ rewrite Keep;[reflexivity|right;lia| |];intro E;apply(f_equal w2n)in E;rewrite A56,frame_slot_offset in E by(pose proof(w2n_lt sp);lia);lia.
+ intro E;apply(f_equal w2n)in E;rewrite A56,frame_slot_offset in E by(pose proof(w2n_lt sp);lia);lia.
+ exact End.
Qed.
End Qz1257.

Module Qz1258.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb81 Qzb6d Qzb61 Qzb6c Qzb58 Qzb7f Qz77 Qz3c8 Qz921 Qz8d4 Qz400 Qz5f Qz162 Qzb42 Qz42a Qz3c Qz3cc Qz3f1 Qz37e Qz61 Qz3f6 Qz3f5.
Import Parameters.
Import Qzb70 Qzb75 Qzb77 Qzb7a Qzb6d Qzb80 Qzb7b Qzb7f Qzb6c Qzb61 Qz921 Qzb58 Qz3c8 Qz37e Qz5f Qz358 Qz3cb Qz8d4 Qz400 Qzb42 Qzb7d Qz3c6 Qz3cc Qz191 Qz61.
Import alignment.
Import Qzb7b Qzb7f Qz620 Qz61f.
Import Qz3f5.
Import Qzb5a Qz3c9.
Import Qzb73 Qzb74 Qzb6f Qzb6d Qz5f Qzb72 Qz4a.
Import Qzb47 Qzb43 Qz40a Qz43b.
Import Qzb76 Qzb6c Qzb42 Qz61.
Import Qzb68 Qzb69 Qzb6a Qzb5e Qz89f Qz623 Qz3ce Qz2a5 ProtectedGlobal.
Import Qzb67 Qz619.
Import Qzb59 Qzb33 Qzb55 Qz8d5 Qz87c Qz895 Qz908 Qz909 Qz90e Qz6be Qz6bc Qz54c.
Import Qz18 Qz358 Qzb7e Qzb79 Qz3cc Qz3c8 Qz37e.
Import Qzb7c Qz2 Qz387.
Import Qz684.
Import Qzb7d Qz3c Qz305.
Import Qzb78 Qz77 Qz3cb Qz191 Qz427 Qz40c Qz89a Qz39b Qz3f1 Qz3c5.
Import Qzb5f Qzb61 Qzb5d Qzb6b Qzb58 Qz42a Qz921 Qz8d4 Qz162 Qz400 Qz3f2.
Import Qz869.
Import finite_map alist.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz881 Qz883 Qz62b.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz31c Qz31f.
Import Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz400 Qz39b Qz3fc Qz3fa Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.

Import Qz40d Qz407 Qz427 Qzb42.
Import Qz50e Qz3c8 Qz3f6.
Import Qzb47 Qzb46 Qz61e Qz8c.
Import Qzb5d Qzb5e Qz620 Qz61f Qz921 Qz909.
Import Qzb67 Qzb55 Qzb33 Qzb59 Qz8d4 Qz39b Qz42a Qz619 Qz400 Qz3f2 Qz162.
Import panSem.
Import asm.
Import Qzc21 Qzb78 Qz346 Qz684 Qz2f9.
Import Qzb58 Qz42a Qz61f Qz3f3 Qz921 Qz162 Qz5f Qz400 Qz427 Qz3f7 Qz425 Qz89f.
Import Qzb82 Qzb81 Qzb80 Qzb7b Qzb74 Qzb75 Qzb76 Qzb77 Qzb6b Qzb69 Qzb5a Qzb7f Qzb7d Qzb7c Qzb7e Qzb79 Qzb6c Qzb47 Qzb5d Qzb46 Qzb5f Qzb6a Qz102b Qzb61 Qz1033 Qzc3f Qzc3e.
Import Qzb33 Qz8d4 Qz39b Qz40c.
Import Qz3 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d.
Import Qz15d Qz4b Qz63 Qz5 Qz64 Qz15c.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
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
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3e Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz3f1 Qz9a Qz3f4 Qz3f6 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz426 Qz423.
Import Qz412 Qz41a Qz422 Qz3bd.
Import Qz40c Qz61a Qz61d Qz402 Qz407 Qz408 Qz40d.
Import Qz61e Qz620 Qz61f Qz40a Qz357 Qz356.
Import Qz4a Qz71 Qz3ce Qz3c9 Qz3f5 Qz358 Qz94 Qz77 Qz2f9.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qzb59 Qz619.
Import Qzb55 Qzb33 Qz8d4 Qz39b Qz42a Qz624 Qzb46 Qz622 Qz3fa Qz400 Qz3f2 Qz162 Qz909.
Import Base.
Import Qz346 Qz29f Qz46b Qzc00.
Import Qzb59 Qz623 Qz8d5 Qzb67 Qzb5e.
Import Qz1034 Qz1035 Qz872 Qz5e1 Qzb55 Qzb56 Qzb57 Qz3dd Qz328.
Import Qzc35 Qz97 Qza1 Qzc36 Qz50f Qz8cf.
Import Qzc3a Qz369 Qzad Qza6 Qzaa.
Import Qzb3 Qz360 Qzb2 Qz64 Qzb1 Qzb0 Qz36a Qzaf Qzac Qz7f Qz65 Qzc3b Qz4c Qz4d.
Import Qzc49 Qzc4b Qzc47 Qzc3c Qzc15 Qzc03 Qz5 Qz195 Qz50 Qz6c Qz8c.
Import Qzc51 Qzc54 Qzc59 Qz9f Qz63.
Import Qzc4f Qz62 Qz88 Qz3e Qz159 Qz366 Qz60.
Import Qz5d Qz131 Qzb9 Qz5c Qz61 Qzc50 Qzc3d Qz18 Qz1b Qz3c Qz71 Qzae Qz49.
Import Qz36b Qzc33 Qza2 Qz39b Qz8db Qzc01 Qzc34 Qzb33.
Import Qzc42 Qz9ae Qzc5f Qzc41 Qz9a9 Qz9ac Qz9ad Qzc14 Qz5f Qz4b Qz3 Qz1 Qz17 Qz8d4 Qz2f5 Qzc63.

Import Qzc61 Qzc40 Qz89a Qzc3e Qz40a Qz162 Qz46.
Import Qzc37 Qzc45 Qzc46 Qzc4c Qzc5a Qzc5b Qzc5c Qzc3f Qzc64 Qzc60 Qzc62 Qz1037.
Import Qz1248 Qz5e Qzc58 Qz40c Qz427.
Open Scope N_scope.
Local Opaque evaluate.
(* Record-level companions of the decoder loop: each active record keeps its node encoding length at +56 (<=hi),
   the branch nodes of active branch records are distinct, and a pending result (mode 0) is none of them. *)
Fixpoint record_extras(m:word_heap)(top:word64)(frames:list witness_frame)(hi:N):Prop:=
match frames with []=>True |_::rest=>(exists w,m(top+n2w 56)%w=panSem.Word w /\w2n w<=hi) /\
record_extras m(theWord(m top))rest hi end.
Fixpoint record_brs(m:word_heap)(top:word64)(frames:list witness_frame):list word64:=
match frames with []=>[] |f::rest=>match f with ExtensionFrame=>[] |BranchFrame _=>[theWord(m(top+n2w 16)%w)] end ++
record_brs m(theWord(m top))rest end.
Fixpoint chain_cells_keep(m m':word_heap)(top:word64)(frames:list witness_frame):Prop:=
match frames with []=>True |_::rest=>m' top=m top /\m'(top+n2w 16)%w=m(top+n2w 16)%w /\m'(top+n2w 56)%w=m(top+n2w 56)%w /\
chain_cells_keep m m'(theWord(m top))rest end.
Lemma chain_cells_records m m' top frames hi:chain_cells_keep m m' top frames ->
record_extras m top frames hi ->record_extras m' top frames hi /\record_brs m' top frames=record_brs m top frames.
Proof.
revert top;induction frames as[|f rest IH];intros top K R;[split;[exact Logic.I|reflexivity]|].
destruct K as(K0 & K16 & K56 & Kr);destruct R as(W & Rr).
destruct(IH _ Kr Rr)as(Rr' & Br).
split;[split;[rewrite K56;exact W|rewrite K0;exact Rr']|].
cbn[record_brs];rewrite K0,Br;destruct f;[reflexivity|rewrite K16;reflexivity].
Qed.
(* Every record cell at or above the chain floor survives a write that misses the chain except the head's 32/40/80. *)
Lemma chain_cells_from_frame m m' lo top frames:witness_chain m lo scratchEnd top frames ->
(forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->m' a=m a) ->
chain_cells_keep m m' top frames.
Proof.
destruct frames as[|f rest];intros Ch Keep;[exact Logic.I|].
destruct Ch as(_ & Lo & Hi & _ & prev & Link & Tail).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)
by(intros o p O P D E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Ne0:forall p,0<p<88 ->top<>(top+n2w p)%w)
by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
split;[apply Keep;[lia|apply Ne0;lia|apply Ne0;lia|apply Ne0;lia]|].
split;[apply Keep;[rewrite Off;lia|apply Ne;lia|apply Ne;lia|apply Ne;lia]|].
split;[apply Keep;[rewrite Off;lia|apply Ne;lia|apply Ne;lia|apply Ne;lia]|].
assert(Deep:forall a,w2n top+88<=w2n a ->m' a=m a).
{ intros a A;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia. }
rewrite Link;cbn[theWord].
clear Keep Link;revert prev Tail Deep;generalize(w2n top+88)as low;intros low prev Tail Deep;revert prev low Tail Deep;induction rest as[|g more IH];intros prev low Tail Deep;[exact Logic.I|].
destruct Tail as(_ & Lo' & Hi' & _ & prev' & Link' & Tail').
assert(Off':forall o,o<88 ->w2n(prev+n2w o)%w=w2n prev+o)by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in Hi';change(dimword 64)with 18446744073709551616;lia).
split;[apply Deep;lia|split;[apply Deep;rewrite Off';lia|split;[apply Deep;rewrite Off';lia|]]].
rewrite Link';cbn[theWord];apply(IH prev' (w2n prev+88) Tail');intros a A;apply Deep;lia.
Qed.
Definition asm_extras {F}(s:state 64 F) top frames mode live kinds hi:=
decoded_extras s live kinds /\record_extras(memory s)top frames hi /\NoDup(record_brs(memory s)top frames) /\
(mode=0 ->forall r,has_word s(strlit "result")r ->r=n2w 0 \/~List.In r(record_brs(memory s)top frames)).
(* Distinct live nodes have disjoint blocks, so in-block words of different nodes differ. *)
Lemma block_words_differ(hp n b:word 64) live kinds o p:trie_blocks(w2n hp)live kinds ->live n ->live b ->n<>b ->
o+8<=trie_block_bytes(kinds n) ->p+8<=trie_block_bytes(kinds b) ->(n+n2w o)%w<>(b+n2w p)%w.
Proof.
intros(Fit & Apart) In Ib Ne O P E;pose proof(Fit n In);pose proof(Fit b Ib);pose proof(w2n_lt hp).
apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia.
destruct(Apart n b In Ib Ne);lia.
Qed.
(* The branch resume step keeps the extras: only the branch's slot (now the pending result), its value/cache words
   (cache length copied from the record's +56 on completion) and the record cursor cells change. *)
Theorem branch_step_extras {F}(s t:state 64 F)(hp sp top branch child saved:word 64) slot rest live kinds hi:
trie_blocks(w2n hp)live kinds ->(forall n,live n ->n<>n2w 0) ->live branch ->kinds branch=branch_block ->
w2n hp<=w2n sp ->hi<=heapEnd ->slot<16 ->
witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->
memory s(top+n2w 16)%w=panSem.Word branch ->memory s top=panSem.Word saved ->
asm_extras s top(BranchFrame slot::rest)0 live kinds hi ->has_word s(strlit "result")child ->
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,witness_branch_value_offset off ->a<>(branch+n2w off)%w) ->
a<>slot_address branch slot ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->memory t a=memory s a) ->
memory t(slot_address branch slot)=panSem.Word child ->
(slot=15 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w) ->
(slot<15 ->memory t(branch+n2w 16)%w=memory s(branch+n2w 16)%w) ->
decoded_extras t live kinds /\chain_cells_keep(memory s)(memory t)top(BranchFrame slot::rest) /\
theWord(memory t(top+n2w 16)%w)=branch /\memory t top=panSem.Word saved.
Proof.
intros Blocks NZ Live Kind HS HiE Index Chain Br Link (( Cache & Edges) & Rec & Dup & Res) Child Keep SlotW L15 L14.
pose proof Chain as(_ & Low & High & _).
pose proof(proj1 Blocks branch Live)as BFit;rewrite Kind in BFit;cbn[trie_block_bytes]in BFit.
pose proof(w2n_lt hp)as HpL.
assert(Bo:forall o,o<176 ->w2n(branch+n2w o)%w=w2n branch+o)by(intros o O;apply frame_slot_offset;lia).
assert(Sl:forall j,j<16 ->w2n(slot_address branch j)=w2n branch+32+j*8)
by(intros j J;unfold slot_address;rewrite Bo by lia;lia).
assert(To:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)
by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia).
assert(Heap:forall a,w2n a<w2n hp ->a<>(top+n2w 32)%w /\a<>(top+n2w 40)%w)
by(intros a A;split;intro E;apply(f_equal w2n)in E;rewrite To in E by lia;lia).
assert(Other:forall n o,live n ->n<>branch ->o+8<=trie_block_bytes(kinds n) ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Ne Fit;pose proof(proj1 Blocks n In)as NF.
assert(A:w2n(n+n2w o)%w=w2n n+o)by(apply frame_slot_offset;lia).
destruct(Heap(n+n2w o)%w ltac:(lia))as(H32 & H40).
apply Keep;[left;lia| |exact(block_words_differ hp n branch live kinds o(32+slot*8)Blocks In Live Ne Fit ltac:(rewrite Kind;cbn[trie_block_bytes];lia))|exact H32|exact H40].
intros off Off;apply(block_words_differ hp n branch live kinds o off Blocks In Live Ne Fit).
rewrite Kind;cbn[trie_block_bytes];destruct Off as[->|[->|[->| ->]]];lia. }
assert(SlotKeep:forall j,j<16 ->j<>slot ->memory t(slot_address branch j)=memory s(slot_address branch j)).
{ intros j J D;destruct(Heap(slot_address branch j)ltac:(rewrite Sl by lia;lia))as(H32 & H40).
apply Keep;[left;rewrite Sl by lia;lia| |intro E;apply(f_equal w2n)in E;rewrite !Sl in E by lia;lia|exact H32|exact H40].
intros off Off E;apply(f_equal w2n)in E;unfold slot_address in E;rewrite !Bo in E by(destruct Off as[->|[->|[->| ->]]];lia).
destruct Off as[->|[->|[->| ->]]];lia. }
assert(Scr:forall a,w2n sp<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a).
{ intros a A N32 N40 _;apply Keep;[right;exact A| |intro E;subst a;rewrite Sl in A by lia;lia|exact N32|exact N40].
intros off Off E;subst a;rewrite Bo in A by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia. }
pose proof(chain_cells_from_frame(memory s)(memory t)(w2n sp)top(BranchFrame slot::rest)Chain Scr)as Cells.
split;[|split;[exact Cells|split;[destruct Cells as(_ & K16 & _);rewrite K16,Br;reflexivity|destruct Cells as(K0 & _);rewrite K0;exact Link]]].
assert(BrIn:List.In branch(record_brs(memory s)top(BranchFrame slot::rest)))by(cbn[record_brs];rewrite Br;left;reflexivity).
assert(ChildNe:child<>branch).
{ destruct(Res eq_refl child Child)as[->|Out];[intro E;exact(NZ branch Live(eq_sym E))|intro E;subst;exact(Out BrIn)]. }
split.
- intros n In;destruct(Cache n In)as(Al & Dom & Len);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=branch))as[->|Ne].
+ destruct(N.eq_dec slot 15)as[->|S15].
* rewrite(L15 eq_refl);destruct Rec as((w & W & Wb) & _);rewrite W;cbn[theWord];lia.
* rewrite(L14 ltac:(lia));exact Len.
+ rewrite Other by(first[exact In|exact Ne|pose proof(trie_minimum_block(kinds n));lia]);exact Len.
- intros n In;pose proof(Edges n In)as E;destruct(decide(n=branch))as[->|Ne].
+ rewrite Kind in E|-*;intros j J;destruct(N.eq_dec j slot)as[->|D].
* unfold slot_at;rewrite SlotW;cbn[theWord];exact ChildNe.
* unfold slot_at;rewrite SlotKeep by assumption;exact(E j J).
+ destruct(kinds n)eqn:K;try exact E.
* rewrite Other by(first[exact In|exact Ne|rewrite K;cbn[trie_block_bytes];lia]);exact E.
* intros j J;unfold slot_at,slot_address;rewrite Other by(first[exact In|exact Ne|rewrite K;cbn[trie_block_bytes];lia]);exact(E j J).
Qed.
End Qz1258.

Module Qz1259.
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
Import Qz18 Qz176 Qz6 Qzf Qz49 Qz2.
Import Qz549 Qz178.
Import Qz54a Qz54c.
Import Qz54e Qz54f Qz159 Qz3e.
Import Qz550 Qz50 Qz54b Qz551.
Import byte alignment.
Import Qz60 Qza3 Qz6bd Qz6bc Qza4 Qz384 Qz46 Qz1b.
Import Qz31 Qz7 Qz8c Qz61 Qza8.
Import Qz6be Qz879.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma nibble_pairs_sound_at {F} d off p:nibble_pairs d off p ->forall (s t:state 64 F) b k x,
has_word s(strlit "out")(b+n2w k)%w ->has_word s(strlit "i")(n2w x) ->
k+2*(x+d)<=dimword 64 ->nibble_prefix s b(k+2*x+off) ->evaluate(p,s)=(None,t) ->nibble_prefix t b(k+2*(x+d)).
Proof.
induction 1 as [|off key src p Dk Ik Limit Pair IH];intros s t b k x D X Room Prefix Run.
- destruct(assignment_state _ _ _ _ Run) as (w & _ & ->);replace (k+2*(x+d)) with (k+2*x+2*d) by lia;exact Prefix.
- destruct(normal_decl _ _ _ _ _ _ Run) as (v & z & Read & Steps & ->).
destruct(loaded_value_small s src v Read) as (w & -> & Small).
set(entry:=set_var key(ValWord w)s) in Steps.
assert(Keys:has_word entry key w /\has_word entry(strlit "out")(b+n2w k)%w /\has_word entry(strlit "i")(n2w x)).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence. }
destruct Keys as (K & O & I);destruct(seq_done _ _ _ _ Steps) as (u & A & Tail).
destruct(seq_done _ _ _ _ Tail) as (y & B & End).
destruct(byte_yields_nibble entry key w true K Small) as (hi & Hi & HSmall).
assert(Ad1:eval entry(nibble_address off)=Some(ValWord(b+n2w(k+2*x+off))%w))
by(rewrite(nibble_address_eval entry(b+n2w k)%w x off O I),<-WORD_ADD_ASSOC,word_add_n2w;replace(k+(2*x+off))with(k+2*x+off)by lia;reflexivity).
pose proof(append_nibble entry u b (k+2*x+off) _ _ hi Prefix ltac:(lia) Ad1 Hi HSmall A) as P1.
pose proof(store_byte_locals _ _ _ _ A) as L1;pose proof(store_byte_locals _ _ _ _ B) as L2.
assert(Keys:has_word u key w /\has_word u(strlit "out")(b+n2w k)%w /\has_word u(strlit "i")(n2w x)) by(unfold has_word;rewrite L1;auto).
destruct Keys as (Ku & Ou & Iu);destruct(byte_yields_nibble u key w false Ku Small) as (lo & Lo & LSmall).
replace (k+2*x+off+1) with (k+2*x+(off+1)) in P1 by lia.
assert(Ad2:eval u(nibble_address(off+1))=Some(ValWord(b+n2w(k+2*x+(off+1)))%w))
by(rewrite(nibble_address_eval u(b+n2w k)%w x(off+1)Ou Iu),<-WORD_ADD_ASSOC,word_add_n2w;replace(k+(2*x+(off+1)))with(k+2*x+(off+1))by lia;reflexivity).
pose proof(append_nibble u y b (k+2*x+(off+1)) _ _ lo P1 ltac:(lia) Ad2 Lo LSmall B) as P2.
replace(k+2*x+(off+1)+1) with (k+2*x+(off+2)) in P2 by lia.
apply(IH y z b k x);[unfold has_word;rewrite L2;exact Ou|unfold has_word;rewrite L2;exact Iu|exact Room|exact P2|exact End].
Qed.
Lemma loop_nibble_prefix_at {F} full d p size b k:
nibble_pairs d 0 p ->byte_assign_block p=true ->nested_stride(strlit "i")p=Some d ->
nested_stride(strlit "out")p=Some 0 ->nested_stride(strlit "n")p=Some 0 ->
0<d ->(full=false ->d=1) ->size+d<dimword 64 ->k+2*size<=dimword 64 ->
forall x (s t:state 64 F),x<=size ->cursor s(strlit "i")(strlit "n")x size ->has_word s(strlit "out")(b+n2w k)%w ->
nibble_prefix s b(k+2*x) ->evaluate(While(chunk_guard(strlit "i")(strlit "n")d full)p,s)=(None,t) ->
exists y,y<=size<y+d /\cursor t(strlit "i")(strlit "n")y size /\has_word t(strlit "out")(b+n2w k)%w /\nibble_prefix t b(k+2*y).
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
assert(P:nibble_prefix u b(k+2*(x+d))) by(apply(nibble_pairs_sound_at d 0 p Shape (dec_clock s) u b k x D I ltac:(lia));[rewrite N.add_0_r;exact Prefix|exact B]).
pose proof(nested_stride_sound _ _ _ Step (dec_clock s) _ I) as I';rewrite B,word_add_n2w in I'.
pose proof(nested_stride_sound _ _ _ Out (dec_clock s) _ D) as D';rewrite B,(proj1 WORD_ADD_0) in D'.
pose proof(nested_stride_sound _ _ _ Len (dec_clock s) _ Narg) as N';rewrite B,(proj1 WORD_ADD_0) in N'.
exact(IH (size-(x+d)) ltac:(lia)(x+d) eq_refl u t Go (conj I' N') D' P E).
Qed.
Theorem key_to_nibbles_at {F} (s t:state 64 F) b k n ret:
has_word s(strlit "out")(b+n2w k)%w ->has_word s(strlit "n")n ->w2n n+4<dimword 64 ->k+2*w2n n<=dimword 64 ->
nibble_prefix s b k ->
evaluate(function_body guestFn_key_to_nibbles,s)=(Some(panSem.Return ret),t) ->nibble_prefix t b(k+2*w2n n).
Proof.
intros D Narg Fits Cap Pre E;destruct(returned_decl _ _ _ _ _ _ _ E) as (zero & final & [= <-] & Run & ->).
set(start:=set_var(strlit "i")(ValWord(n2w 0))s) in Run.
destruct(seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ nibble_four_body a b w eq_refl) Run) as (u & Wide & Tail).
destruct(seq_return_after _ _ _ _ _ (fun a b w=>byte_loop_no_return _ nibble_one_body a b w eq_refl) Tail) as (z & Narrow & Ret).
assert(DS:has_word start(strlit "out")(b+n2w k)%w) by(unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Cur:cursor start(strlit "i")(strlit "n")0(w2n n)) by(unfold cursor,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,n2w_w2n;auto).
destruct(loop_nibble_prefix_at true 4 nibble_four_body (w2n n)b k(proj1 guest_nibble_pairs) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(discriminate) Fits Cap 0 start u ltac:(lia) Cur DS ltac:(rewrite N.mul_0_r,N.add_0_r;exact Pre) Wide) as (x & Bound & C & Du & Data).
destruct(loop_nibble_prefix_at false 1 nibble_one_body (w2n n)b k(proj2 guest_nibble_pairs) eq_refl eq_refl eq_refl eq_refl ltac:(lia) ltac:(auto) ltac:(lia) Cap x u z (proj1 Bound) C Du Data Narrow) as (y & Stop & _ & _ & Full).
assert(Eq:y=w2n n) by lia;subst y;pose proof(return_zero_state _ _ _ Ret) as ->;exact Full.
Qed.
End Qz1259.

Module Qz125a.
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
Import Qza9 Qz1259 Qz879 Qz6be Qz6bc Qz6bd.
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
Lemma compact_first_nibble {F} g src (s t:state 64 F) dst :
has_word s (strlit "out") dst -> has_word s (strlit "k") (n2w 0) ->
(exists w,eval s src=Some(ValWord w) /\w2n w<16) ->evaluate(compact_prefix g src,s)=(None,t) ->
exists k:N,k<=1 /\ has_word t (strlit "k") (n2w k) /\ nibble_prefix t dst k.
Proof.
intros D K(v & V & Sv) E;unfold compact_prefix in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (eval s g) as [[[w]| | ]|];try discriminate E;destruct (negb _).
- destruct (seq_done _ _ _ _ E) as (u & W & SetK).
destruct (assignment_state _ _ _ _ SetK) as (one & [= <-] & ->).
assert(Dv:eval s(Var Local(strlit "out"))=Some(ValWord dst))by exact D.
destruct(small_store s u(Var Local(strlit "out"))src dst v Dv V Sv W)as(New & _).
exists 1;split;[lia|split;[unfold has_word;cbn [locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity|]].
intros j J;assert(j=0)as ->by lia;rewrite(proj1 WORD_ADD_0);exact New.
- rewrite evaluate_eqn in E;injection E as <-;exists 0;split;[lia|split;[exact K|intros j J;lia]].
Qed.

Theorem compact_node_nibbles {F} (s t:state 64 F) hp fp sp p n val :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(function_body guestFn_compact_to_nibbles,s)=(Some(panSem.Return val),t) ->
expanded_compact s t hp fp sp n val /\
(forall len leaf,val=panSem.RStruct[ValWord hp;ValWord len;ValWord leaf] ->nibble_prefix t hp(w2n len)).
Proof.
intros M Ptr O P Narg E;unfold function_body in E;cbn [guestFn_compact_to_nibbles body] in E.
apply after_mpt_guard in E;[|exact (proj1 M)].
Ltac decl E name V := let u:=fresh "decl_state" in let B:=fresh "B" in
destruct (returned_decl _ _ _ _ _ _ _ E) as (name & u & V & B & ->);clear E;rename B into E.
decl E byte0 Byte;destruct(loaded_value_small _ _ _ Byte)as(c0w & -> & C0s);decl E first_nibble First;decl E leaf Leaf.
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
assert(Kc:has_word entry(strlit "c0")c0w).
{ unfold entry,start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
destruct(byte_yields_nibble entry(strlit "c0")c0w false Kc C0s)as(nv & Ev & Sv).
destruct (compact_first_byte _ _ entry u hp D K Write) as (k & Max & Ku & Loc & G & High).
destruct (compact_first_nibble _ _ entry u hp D K (ex_intro _ nv(conj Ev Sv)) Write) as (k' & Max' & Ku' & Pre).
assert(k'=k)as ->.
{ unfold has_word in Ku,Ku';rewrite Ku in Ku';injection Ku' as Ke;
change(dimword 64)with 18446744073709551616 in Ke;rewrite !N.mod_small in Ke by lia;lia. }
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
assert(NibT:nibble_prefix done0 hp(k+2*w2n(n-n2w 1)%w)).
{ assert(Dk:FLOOKUP guest_table (strlit "key_to_nibbles")=
Some ([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One))) by (vm_compute;reflexivity).
pose proof Look as L2;unfold lookup_code in L2;rewrite Dk in L2;destruct (_ && _)%bool;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of Convert with evaluate(_,?st)=_=>apply(key_to_nibbles_at st done0 hp k(n-n2w 1)%w result0) end;[| |rewrite Sub;lia|rewrite Sub;pose proof (w2n_lt (heap_next hp (n2w 2*n)%w));clear -NZ Room H Max;lia|exact Pre|exact Convert];
unfold has_word;cbn [set_locals locals];repeat rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite evaluate_eqn in Ret;cbn [evaluate_body eval extra.OPT_MMAP set_locals locals] in Ret;rewrite Du,Ku,Nu,Fu in Ret.
cbn [option.OPTION_BIND] in Ret;repeat rewrite (proj1 WORD_ADD_0) in Ret.
match type of Ret with context [if ?cond then _ else _]=>destruct cond end;[injection Ret as <- <-|discriminate].
assert(LenW:w2n(n2w k+n2w 2*(n-n2w 1))%w=k+2*w2n(n-n2w 1)%w).
{ unfold word_add,word_mul;rewrite !w2n_n2w;change (dimword 64) with 18446744073709551616 in *.
change (2 mod 18446744073709551616) with 2;rewrite Sub,!N.mod_small by lia;lia. }
split.
2:{ intros len leaf Eq;injection Eq as <- <-;rewrite (proj1 WORD_ADD_0),LenW;exact NibT. }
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
End Qz125a.

Module Qz125b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz5 Qz1 Qz17 Qz5f Qz4b Qz63 Qz9c Qza1 Qz8c Qz8b Qz97 Qza9 Qzaa.
Import Qzab Qzad Qz366 Qz367 Qz368 Qza6.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz17 Qz5f Qz70 Qz6c Qz71 Qz8b Qz49 Qz63 Qz1.
Import Qz8c Qz51 Qz52 Qz5e.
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
Import Qz369 Qza9 Qz125a Qz6be Qz54c Qz6bc Qz1037.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Corollary compact_call_nibbles {F} p n pc ls sh (s t:state 64 F) hp fp sp val :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
lookup_code guest_table (strlit "compact_to_nibbles") [ValWord p;ValWord n]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return val),t) -> expanded_compact s t hp fp sp n val /\
(forall len leaf,val=panSem.RStruct[ValWord hp;ValWord len;ValWord leaf] ->nibble_prefix t hp(w2n len)).
Proof.
assert (D:FLOOKUP guest_table (strlit "compact_to_nibbles")=
Some ([(strlit "p",One);(strlit "n",One)],(function_body guestFn_compact_to_nibbles,Comb [One;One;One])))
by (vm_compute;reflexivity).
intros M P O L E;unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
eapply compact_node_nibbles in E;[exact E|exact M|exact P|exact O| |];
match goal with |- has_word _ ?key ?word => change (FLOOKUP (FEMPTY |+ (strlit "p",ValWord p) |+ (strlit "n",ValWord n)) key=Some(ValWord word)) end;rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem pair_prefix_paths {F} (s t:state 64 F) hp fp sp arr p n out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "arr") arr -> has_word s (strlit "p") p -> has_word s (strlit "n") n ->
evaluate(fst alternatives,s)=(Some(panSem.Return out),t) ->
exists entry final hp' path len flag,
mapped entry /\ arena_pointers entry hp' fp sp /\ ordered_arenas hp' fp sp /\ w2n hp<=w2n hp' /\
old_heap_words s entry hp /\ has_word entry (strlit "arr") arr /\
has_word entry (strlit "p") p /\ has_word entry (strlit "n") n /\
FLOOKUP (locals entry) (strlit "cn")=Some(panSem.RStruct [ValWord path;ValWord len;ValWord flag]) /\
globals t=globals final /\ memory t=memory final /\ evaluate(compact_continuation,entry)=(Some(panSem.Return out),final) /\
path=hp /\ w2n hp+w2n len<=w2n hp' /\ nibble_prefix entry path(w2n len) /\ be entry=be s.
Proof.
intros M Ptr O A P Narg E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & pi0 & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
pose proof (returned_item_words _ _ _ _ (set_locals ls (dec_clock s)) _ _ L (proj1 M) Run) as (tag & key & size & total & ->).
assert (Fr:Qz97.framed s (set_locals ls (dec_clock s)) hp fp sp) by (split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;intros;reflexivity]]]).
destruct (item_framed _ _ _ _ L _ _ _ _ _ _ _ Fr Run) as (Mz & Oz & Pz & Low & High).
apply after_mpt_guard in Tail;[|exact (proj1 Mz)].
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as (args & block & ls2 & rt2 & cn0 & done0 & final & Values & Look & Call & Finish & ->).
cbn [extra.OPT_MMAP eval set_var set_locals locals] in Values;rewrite FLOOKUP_UPDATE in Values;injection Values as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 Mz) in Look.
match type of Call with evaluate(_,set_locals _ ?st)=_=>pose proof(compact_call_old_heap _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call) as Old;destruct (compact_call_nibbles _ _ _ _ _ st done0 hp fp sp _ Mz Pz Oz Look Call) as ((len & flag & -> & Fit & Room & Pt & Ot & High2) & Nib) end.
match type of Finish with evaluate(_,?st)=_=>exists st end.
exists final,(heap_next hp (n2w 2*size)%w),hp,len,flag.
split;[exact (mapped_preserved _ _ _ _ Call Mz)|split;[exact Pt|split;[exact Ot|split;[clear -Room;lia|split]]]].
- intros a Bound;change (memory done0 a=memory s a);rewrite Old by exact Bound;apply(proj2(proj2 Low));destruct O as (_ & H & Fp & _);lia.
- split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[reflexivity|split;[lia|split;[exact(Nib len flag eq_refl)|]]]]]]]]]].
8:{ destruct(evaluate_invariants _ _ _ _ Call)as(_ & _ & B1 & _);destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & B2 & _).
cbn[set_var set_locals be]in B1,B2|-*;rewrite B1;exact B2. }
all:try reflexivity;try exact Finish;
unfold has_word;cbn [set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;assumption || reflexivity.
Qed.
(* A nibble slice survives any memory change that keeps the words below an aligned bound covering it. *)
Lemma nibble_prefix_frame {F}(s t:state 64 F)(key:word 64) n(bound:word 64):
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n bound ->memory t a=memory s a) ->
w2n key+n<=w2n bound ->aligned 3 bound ->n<dimword 64 ->w2n key+n<dimword 64 ->
nibble_prefix s key n ->nibble_prefix t key n.
Proof.
intros D Be Old Fit Al Nd Kd Pre j J;destruct(Pre j J)as(w & L & Sm);exists w;split;[|exact Sm].
unfold loaded_byte,mem_load_byte in *;rewrite D,Be.
assert(A:w2n(byte_align(key+n2w j)%w)+8<=w2n bound).
{ rewrite byte_align_w2n.
assert(P:w2n(key+n2w j)%w=w2n key+j)by(apply frame_slot_offset;lia).
rewrite P;apply aligned_iff in Al;change(w2n bound mod 8=0)in Al.
assert(Bd:w2n bound=w2n bound/8*8)by(pose proof(N.div_mod(w2n bound)8 ltac:(discriminate));lia).
assert(Q:(w2n key+j)/8<w2n bound/8)by(apply N.div_lt_upper_bound;[discriminate|lia]).
lia. }
rewrite Old by exact A;exact L.
Qed.
End Qz125b.

Module Qz125c.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb81 Qzb6d Qzb61 Qzb6c Qzb58 Qzb7f Qz77 Qz3c8 Qz921 Qz8d4 Qz400 Qz5f Qz162 Qzb42 Qz42a Qz3c Qz3cc Qz3f1 Qz37e Qz61 Qz3f6 Qz3f5.
Import Parameters.
Import Qzb70 Qzb75 Qzb77 Qzb7a Qzb6d Qzb80 Qzb7b Qzb7f Qzb6c Qzb61 Qz921 Qzb58 Qz3c8 Qz37e Qz5f Qz358 Qz3cb Qz8d4 Qz400 Qzb42 Qzb7d Qz3c6 Qz3cc Qz191 Qz61.
Import alignment.
Import Qzb7b Qzb7f Qz620 Qz61f.
Import Qz3f5.
Import Qzb5a Qz3c9.
Import Qzb73 Qzb74 Qzb6f Qzb6d Qz5f Qzb72 Qz4a.
Import Qzb47 Qzb43 Qz40a Qz43b.
Import Qzb76 Qzb6c Qzb42 Qz61.
Import Qzb68 Qzb69 Qzb6a Qzb5e Qz89f Qz623 Qz3ce Qz2a5 ProtectedGlobal.
Import Qzb67 Qz619.
Import Qzb59 Qzb33 Qzb55 Qz8d5 Qz87c Qz895 Qz908 Qz909 Qz90e Qz6be Qz6bc Qz54c.
Import Qz18 Qz358 Qzb7e Qzb79 Qz3cc Qz3c8 Qz37e.
Import Qzb7c Qz2 Qz387.
Import Qz684.
Import Qzb7d Qz3c Qz305.
Import Qzb78 Qz77 Qz3cb Qz191 Qz427 Qz40c Qz89a Qz39b Qz3f1 Qz3c5.
Import Qzb5f Qzb61 Qzb5d Qzb6b Qzb58 Qz42a Qz921 Qz8d4 Qz162 Qz400 Qz3f2.
Import Qz869.
Import finite_map alist.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz881 Qz883 Qz62b.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz31c Qz31f.
Import Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz400 Qz39b Qz3fc Qz3fa Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.

Import Qz40d Qz407 Qz427 Qzb42.
Import Qz50e Qz3c8 Qz3f6.
Import Qzb47 Qzb46 Qz61e Qz8c.
Import Qzb5d Qzb5e Qz620 Qz61f Qz921 Qz909.
Import Qzb67 Qzb55 Qzb33 Qzb59 Qz8d4 Qz39b Qz42a Qz619 Qz400 Qz3f2 Qz162.
Import panSem.
Import asm.
Import Qzc21 Qzb78 Qz346 Qz684 Qz2f9.
Import Qzb58 Qz42a Qz61f Qz3f3 Qz921 Qz162 Qz5f Qz400 Qz427 Qz3f7 Qz425 Qz89f.
Import Qzb82 Qzb81 Qzb80 Qzb7b Qzb74 Qzb75 Qzb76 Qzb77 Qzb6b Qzb69 Qzb5a Qzb7f Qzb7d Qzb7c Qzb7e Qzb79 Qzb6c Qzb47 Qzb5d Qzb46 Qzb5f Qzb6a Qz102b Qzb61 Qz1033 Qzc3f Qzc3e.
Import Qzb33 Qz8d4 Qz39b Qz40c.
Import Qz3 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d.
Import Qz15d Qz4b Qz63 Qz5 Qz64 Qz15c.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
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
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3e Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz3f1 Qz9a Qz3f4 Qz3f6 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz426 Qz423.
Import Qz412 Qz41a Qz422 Qz3bd.
Import Qz40c Qz61a Qz61d Qz402 Qz407 Qz408 Qz40d.
Import Qz61e Qz620 Qz61f Qz40a Qz357 Qz356.
Import Qz4a Qz71 Qz3ce Qz3c9 Qz3f5 Qz358 Qz94 Qz77 Qz2f9.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qzb59 Qz619.
Import Qzb55 Qzb33 Qz8d4 Qz39b Qz42a Qz624 Qzb46 Qz622 Qz3fa Qz400 Qz3f2 Qz162 Qz909.
Import Base.
Import Qz346 Qz29f Qz46b Qzc00.
Import Qzb59 Qz623 Qz8d5 Qzb67 Qzb5e.
Import Qz1034 Qz1035 Qz872 Qz5e1 Qzb55 Qzb56 Qzb57 Qz3dd Qz328.
Import Qzc35 Qz97 Qza1 Qzc36 Qz50f Qz8cf.
Import Qzc3a Qz369 Qzad Qza6 Qzaa.
Import Qzb3 Qz360 Qzb2 Qz64 Qzb1 Qzb0 Qz36a Qzaf Qzac Qz7f Qz65 Qzc3b Qz4c Qz4d.
Import Qzc49 Qzc4b Qzc47 Qzc3c Qzc15 Qzc03 Qz5 Qz195 Qz50 Qz6c Qz8c.
Import Qzc51 Qzc54 Qzc59 Qz9f Qz63.
Import Qzc4f Qz62 Qz88 Qz3e Qz159 Qz366 Qz60.
Import Qz5d Qz131 Qzb9 Qz5c Qz5e Qz61 Qzc50 Qzc3d Qz18 Qz1b Qz3c Qz71 Qzae Qz49.
Import Qz36b Qzc33 Qza2 Qz39b Qz8db Qz427 Qz40c Qzc01 Qzc34 Qzb33.
Import Qzc42 Qz9ae Qzc5f Qzc41 Qz9a9 Qz9ac Qz9ad Qzc14 Qz5f Qz4b Qz3 Qz1 Qz17 Qz8d4 Qz2f5 Qzc63.

Import Qzc61 Qzc40 Qz89a Qzc3e Qz40a Qz162 Qz46.
Import Qzc37 Qzc45 Qzc46 Qzc4c Qzc5a Qzc5b Qzc5c Qzc3f Qzc64 Qzc60 Qzc62 Qz1037.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz1248 Qz90d Qz63 Qz8c Qz97.
Local Opaque guest_table.
Local Example leaf_item_binding:
leaf_arm=DecCall(strlit "vi")(Comb[One;One;One;One])(strlit "rlp_item")
(item_descriptor_args (strlit "arr")1) after_witness_leaf_item.
Proof. reflexivity. Qed.
Local Transparent guest_table.
Local Example leaf_constructor_lookup:
FLOOKUP guest_table(strlit "node_new_leaf")=
Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],
(function_body guestFn_node_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Theorem decoded_leaf_keys {F}(s t:state 64 F) hp fp sp arr path path_len flag p n lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->bounded_descriptors s arr 2 lo hi ->hi<dimword 64 ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord path_len;ValWord flag]) ->
has_word s(strlit "p")p ->has_word s(strlit "n")n ->
evaluate(leaf_arm,s)=(Some(panSem.Return out),t) ->
exists ptr len,out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\
memory t(hp+n2w 48)%w=panSem.Word ptr /\memory t(hp+n2w 56)%w=panSem.Word len /\
lo<=w2n ptr /\w2n ptr+w2n len<=hi /\memory t hp=panSem.Word(n2w 1) /\memory t(hp+n2w 16)%w=panSem.Word n /\
memory t(hp+n2w 32)%w=panSem.Word path /\memory t(hp+n2w 40)%w=panSem.Word path_len /\
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\memaddrs t=memaddrs s /\be t=be s.
Proof.
intros Map Arena Ord Arr Rows Limit Path P N Run.
pose proof(decode_leaf_node s t hp fp sp path path_len flag p n out Map Arena Ord Path P N Run)
as(Returned & _ & _).
rewrite leaf_item_binding in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & parsed & last & Args & Look & Parse & Tail & ->).
destruct(returned_item_from_descriptor s parsed (strlit "arr") arr 1 2 lo hi
args body ls rt val Map Arr Rows ltac:(lia) Limit Args Look Parse)
as(tag & ptr & len & total & -> & Lo & Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:Qz97.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(item_framed _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)
as(Mapped & Ordered & Pointers & BelowF & _).
unfold after_witness_leaf_item in Tail.
set(before:=set_var(strlit "vi")(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total])
(set_locals(locals s)parsed))in Tail.
pose proof(proj1 Mapped)as C.
apply after_mpt_guard in Tail;[|exact C].
destruct(returned_bind_state _ _ _ _ _ _ _ _ Tail)
as(values & leaf & le & sh & result & made & last' & Values & Lookup & Construct & Finish & ->).
unfold before in Values;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values.
rewrite !FLOOKUP_UPDATE,Path in Values;injection Values as <-.
change(code before)with(code parsed)in Lookup;unfold lookup_code in Lookup;rewrite C,leaf_constructor_lookup in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
lazymatch type of Construct with evaluate(_,?st)=_=>set(make:=st)in Construct end.
set(fields:=FEMPTY |+ (strlit "nib",ValWord path) |+ (strlit "nlen",ValWord path_len)
|+ (strlit "vptr",ValWord ptr) |+ (strlit "vlen",ValWord len)).
assert(Env:locals make=fields)by reflexivity.
assert(Locals:has_word make(strlit "nib")path /\has_word make(strlit "nlen")path_len /\
has_word make(strlit "vptr")ptr /\has_word make(strlit "vlen")len).
{ unfold has_word;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct Locals as(A & B & X & Y).
pose proof(allocated_trie_leaf_values make made hp path path_len ptr len result C (proj1 Pointers) A B X Y Construct)
as(_ & Ptr & Len).
pose proof(leaf_publishes_tag make made hp path path_len ptr len result C
(proj1 Pointers) A B X Y Construct)as Tag.
assert(Sc:scalar_bindings(map strlit["nib";"nlen";"vptr";"vlen"])make).
{ intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(published_leaf_key_fields make made hp path path_len ptr len result C (proj1 Pointers) (proj1(proj2 Ordered)) A B X Y Construct)as(K32 & K40).
destruct(leaf_fresh make made hp result C (proj1 Pointers) (proj1(proj2 Ordered)) Sc Construct)
as(-> & _ & _ & _ & Outside).
lazymatch type of Finish with evaluate(_,?st)=_=>set(leaf_entry:=st)in Finish end.
assert(Leaf:has_word leaf_entry(strlit "lf")hp)
by(unfold leaf_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Older:has_word leaf_entry(strlit "p")p /\has_word leaf_entry(strlit "n")n)
by(unfold leaf_entry,before,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Older as(Pval & Nval).
destruct(return_after_store _ _ _ _ _ _ Finish)as(u & First & Next).
destruct(return_after_store _ _ _ _ _ _ Next)as(v & Second & Return).
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & _).
assert(Lf:has_word u(strlit "lf")hp)by(unfold has_word;now rewrite Lu).
assert(Nf:has_word u(strlit "n")n)by(unfold has_word;now rewrite Lu).
destruct(stored_word leaf_entry u _ (Var Local(strlit "p")) _ _ (increment_eval leaf_entry _ _ (n2w 8) Leaf) Pval First)as(_ & _ & Keep1).
destruct(stored_word u v _ (Var Local(strlit "n")) _ _ (increment_eval u _ _ (n2w 16) Lf) Nf Second)as(_ & Stored2 & Keep2).
pose proof(f_equal (@memory _ _) (returned_empty_locals _ _ _ _ Return):memory last'=memory v)as Mem.
assert(Keep:forall off,off=48 \/off=56 ->memory v(hp+n2w off)%w=memory made(hp+n2w off)%w).
{ intros off [->| ->];rewrite Keep2,Keep1;try reflexivity;
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
exists ptr,len;split;[exact Returned|split;[|split;[|split;[exact Lo|split;[exact Hi|split;[|split;[|split;[|split;[|split;[|split]]]]]]]]]].
- change(memory last'(hp+n2w 48)%w=panSem.Word ptr);rewrite Mem,Keep;[exact Ptr|auto].
- change(memory last'(hp+n2w 56)%w=panSem.Word len);rewrite Mem,Keep;[exact Len|auto].
- change(memory last' hp=panSem.Word(n2w 1));rewrite Mem,Keep2,Keep1;[exact Tag| |].
all:intro E;rewrite <-(proj1 WORD_ADD_0 hp)in E at 1;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- change(memory last'(hp+n2w 16)%w=panSem.Word n);rewrite Mem;exact Stored2.
- change(memory last'(hp+n2w 32)%w=panSem.Word path);rewrite Mem,Keep2,Keep1;[exact K32| |];
intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- change(memory last'(hp+n2w 40)%w=panSem.Word path_len);rewrite Mem,Keep2,Keep1;[exact K40| |];
intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
- intros a Low;change(memory last' a=memory s a);rewrite Mem.
pose proof(w2n_lt hp)as HL;pose proof Ord as(_ & Hl & Fp & _);change scratchStart with 2952790016 in Hl,Fp.
assert(N8:a<>(hp+n2w 8)%w)by(intro E;subst a;rewrite frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(N16:a<>(hp+n2w 16)%w)by(intro E;subst a;rewrite frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep2 by exact N16;rewrite Keep1 by exact N8.
change(memory made a=memory s a);rewrite Outside by(left;lia).
change(memory parsed a=memory s a);apply(proj2(proj2 BelowF));lia.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Be & _);exact Be.
Qed.
End Qz125c.

Module Qz125d.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb81 Qzb6d Qzb61 Qzb6c Qzb58 Qzb7f Qz77 Qz3c8 Qz921 Qz8d4 Qz400 Qz5f Qz162 Qzb42 Qz42a Qz3c Qz3cc Qz3f1 Qz37e Qz61 Qz3f6 Qz3f5.
Import Parameters.
Import Qzb70 Qzb75 Qzb77 Qzb7a Qzb6d Qzb80 Qzb7b Qzb7f Qzb6c Qzb61 Qz921 Qzb58 Qz3c8 Qz37e Qz5f Qz358 Qz3cb Qz8d4 Qz400 Qzb42 Qzb7d Qz3c6 Qz3cc Qz191 Qz61.
Import alignment.
Import Qzb7b Qzb7f Qz620 Qz61f.
Import Qz3f5.
Import Qzb5a Qz3c9.
Import Qzb73 Qzb74 Qzb6f Qzb6d Qz5f Qzb72 Qz4a.
Import Qzb47 Qzb43 Qz40a Qz43b.
Import Qzb76 Qzb6c Qzb42 Qz61.
Import Qzb68 Qzb69 Qzb6a Qzb5e Qz89f Qz623 Qz3ce Qz2a5 ProtectedGlobal.
Import Qzb67 Qz619.
Import Qzb59 Qzb33 Qzb55 Qz8d5 Qz87c Qz895 Qz908 Qz909 Qz90e Qz6be Qz6bc Qz54c.
Import Qz18 Qz358 Qzb7e Qzb79 Qz3cc Qz3c8 Qz37e.
Import Qzb7c Qz2 Qz387.
Import Qz684.
Import Qzb7d Qz3c Qz305.
Import Qzb78 Qz77 Qz3cb Qz191 Qz427 Qz40c Qz89a Qz39b Qz3f1 Qz3c5.
Import Qzb5f Qzb61 Qzb5d Qzb6b Qzb58 Qz42a Qz921 Qz8d4 Qz162 Qz400 Qz3f2.
Import Qz869.
Import finite_map alist.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz881 Qz883 Qz62b.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz31c Qz31f.
Import Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz400 Qz39b Qz3fc Qz3fa Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.

Import Qz40d Qz407 Qz427 Qzb42.
Import Qz50e Qz3c8 Qz3f6.
Import Qzb47 Qzb46 Qz61e Qz8c.
Import Qzb5d Qzb5e Qz620 Qz61f Qz921 Qz909.
Import Qzb67 Qzb55 Qzb33 Qzb59 Qz8d4 Qz39b Qz42a Qz619 Qz400 Qz3f2 Qz162.
Import panSem.
Import asm.
Import Qzc21 Qzb78 Qz346 Qz684 Qz2f9.
Import Qzb58 Qz42a Qz61f Qz3f3 Qz921 Qz162 Qz5f Qz400 Qz427 Qz3f7 Qz425 Qz89f.
Import Qzb82 Qzb81 Qzb80 Qzb7b Qzb74 Qzb75 Qzb76 Qzb77 Qzb6b Qzb69 Qzb5a Qzb7f Qzb7d Qzb7c Qzb7e Qzb79 Qzb6c Qzb47 Qzb5d Qzb46 Qzb5f Qzb6a Qz102b Qzb61 Qz1033 Qzc3f Qzc3e.
Import Qzb33 Qz8d4 Qz39b Qz40c.
Import Qz3 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d.
Import Qz15d Qz4b Qz63 Qz5 Qz64 Qz15c.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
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
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3e Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz3f1 Qz9a Qz3f4 Qz3f6 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz426 Qz423.
Import Qz412 Qz41a Qz422 Qz3bd.
Import Qz40c Qz61a Qz61d Qz402 Qz407 Qz408 Qz40d.
Import Qz61e Qz620 Qz61f Qz40a Qz357 Qz356.
Import Qz4a Qz71 Qz3ce Qz3c9 Qz3f5 Qz358 Qz94 Qz77 Qz2f9.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qzb59 Qz619.
Import Qzb55 Qzb33 Qz8d4 Qz39b Qz42a Qz624 Qzb46 Qz622 Qz3fa Qz400 Qz3f2 Qz162 Qz909.
Import Base.
Import Qz346 Qz29f Qz46b Qzc00.
Import Qzb59 Qz623 Qz8d5 Qzb67 Qzb5e.
Import Qz1034 Qz1035 Qz872 Qz5e1 Qzb55 Qzb56 Qzb57 Qz3dd Qz328.
Import Qzc35 Qzc36 Qz50f Qz8cf.
Import Qzc39 Qz397.
Import Qz68 Qza1 Qz97.
Import Qzc3a Qz369 Qzad Qza6 Qzaa.
Import Qzb3 Qz360 Qzb2 Qz64 Qzb1 Qzb0 Qz36a Qzaf Qzac Qz7f Qz65 Qzc3b Qz4c Qz4d.
Import Qzc49 Qzc4b Qzc47 Qzc3c Qzc15 Qzc03 Qz5 Qz195 Qz50 Qz6c Qz8c.
Import Qzc51 Qzc54 Qzc59 Qz9f Qz63.
Import Qzc4f Qz62 Qz88 Qz3e Qz159 Qz366 Qz60.
Import Qz5d Qz131 Qzb9 Qz5c Qz5e Qz61 Qzc50 Qzc3d Qz18 Qz1b Qz3c Qz71 Qzae Qz49.
Import Qz36b Qzc33 Qza2 Qz39b Qz8db Qz427 Qz40c Qzc01 Qzc34 Qzb33.
Import Qzc42 Qz9ae Qzc5f Qzc41 Qz9a9 Qz9ac Qz9ad Qzc14 Qz5f Qz4b Qz3 Qz1 Qz17 Qz8d4 Qz2f5 Qzc63.

Import Qzc61 Qzc40 Qz89a Qzc3e Qz40a Qz162 Qz46.
Import Qzc37 Qzc45 Qzc46 Qzc4c Qzc5a Qzc5b Qzc5c Qzc3f Qzc64 Qzc60 Qzc62 Qz1037.
Open Scope N_scope.
Local Opaque evaluate.
Import Qzc3a Qz1248 Qz125b Qz125c Qz909 Qz908 Qz87c Qz895 Qz6be Qz1037 Qz39b.
Import alignment.
(* Old key paths survive any change that keeps memory below the old heap pointer; new nodes lie at or above it. *)
Lemma old_paths_survive {F}(s t:state 64 F)(hp next:word 64) live kinds more ks:
separated_graph_paths s(w2n hp)live kinds ->trie_blocks(w2n hp)live kinds ->aligned 3 hp ->w2n hp<=w2n next ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
forall n,live n ->path_block(ks n) ->exists key len,memory t(n+n2w 32)%w=Word key /\memory t(n+n2w 40)%w=Word len /\
(len=n2w 0 \/nibble_slice t key len(w2n next)) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell more ks).
Proof.
intros Sep Blocks Al Grow D Be Old Fresh Same n In Pb.
rewrite Same in Pb by exact In.
destruct(Sep n In Pb)as(key & len & P & L & Sl & Dj).
pose proof(proj1 Blocks n In)as Fit;pose proof(w2n_lt hp)as HL.
assert(Pb40:40+8<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn[trie_block_bytes];lia).
exists key,len;split;[rewrite Old;[exact P|rewrite frame_slot_offset by lia;lia]|split;[rewrite Old;[exact L|rewrite frame_slot_offset by lia;lia]|split]].
- destruct Sl as[Z|(Kf & Pre)];[now left|right].
split;[lia|].
apply(nibble_prefix_frame s t key(w2n len)hp D Be Old Kf Al);[pose proof(w2n_lt len);lia|lia|exact Pre].
- intros x Cx(m & Im & Lo & Hi).
destruct(Fresh m Im)as[Om|Nm].
+ apply(Dj x Cx);exists m;split;[exact Om|rewrite <-(Same m Om);lia].
+ destruct Cx as(i & I & ->).
destruct Sl as[Z|(Kf & _)];[subst len;change(w2n(n2w 0:word 64))with 0 in I;lia|].
rewrite byte_align_w2n in Lo.
assert(Pk:w2n(key+n2w i)%w=w2n key+i)by(apply frame_slot_offset;pose proof(w2n_lt len);lia).
rewrite Pk in Lo;pose proof(N.mul_div_le(w2n key+i)8 ltac:(discriminate));lia.
Qed.
(* A fresh path node whose key slice lies between the old heap pointer and the node itself. *)
Lemma new_path_disjoint(key len base:word 64) live kinds more ks(hp:word 64):
w2n hp<=w2n key ->w2n key+w2n len<=w2n base ->trie_blocks(w2n hp)live kinds ->aligned 3 hp ->
(forall n,more n ->live n \/n=base) ->(forall n,live n ->ks n=kinds n) ->
disjoint_cells(nibble_cells key(w2n len))(live_node_cell more ks).
Proof.
intros Lo Hi Blocks Al More Same x(i & I & ->)(m & Im & L & U).
rewrite byte_align_w2n in L,U.
assert(P:w2n(key+n2w i)%w=w2n key+i)by(apply frame_slot_offset;pose proof(w2n_lt base);lia).
rewrite P in L,U;pose proof(N.mul_div_le(w2n key+i)8 ltac:(discriminate)).
assert(Q:w2n key+i<8+(w2n key+i)/8*8)by(pose proof(N.mod_lt(w2n key+i)8 ltac:(discriminate));pose proof(N.div_mod(w2n key+i)8 ltac:(discriminate));lia).
destruct(More m Im)as[Om| ->].
- pose proof(proj1 Blocks m Om);rewrite(Same m Om)in U.
apply aligned_iff in Al;change(w2n hp mod 8=0)in Al.
assert(Bd:w2n hp=w2n hp/8*8)by(pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia).
assert(Dv:w2n hp/8<=(w2n key+i)/8)by(apply N.div_le_mono;[discriminate|lia]).
lia.
- lia.
Qed.

Local Lemma trie_blocks_raise hp upper kinds live:
hp<=upper ->trie_blocks hp live kinds ->trie_blocks upper live kinds.
Proof.
intros Grow [Fit Sep];split;[intros n In;exact(N.le_trans _ _ _ (Fit n In)Grow)|exact Sep].
Qed.
Local Lemma fresh_kind_extends (hp base:word 64) kinds live kind:
trie_blocks(w2n hp)live kinds ->w2n hp<=w2n base ->
forall node,live node ->(live node \/node=base) /\extended_kind kinds base kind node=kinds node.
Proof.
intros(Fit & _) Grow n In;split;[left;exact In|].
unfold extended_kind;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn [trie_block_bytes]in Fit;lia.
Qed.
Local Example witness_list_binding_shape:list_site=witness_list_binding.
Proof. reflexivity. Qed.
Local Example list_slices_lookup:
FLOOKUP guest_table(strlit "rlp_list_to_slices")=
Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma list_slice_call_args(data rem:word 64):
lookup_code guest_table(strlit "rlp_list_to_slices")[ValWord data;ValWord rem]=
Some(function_body guestFn_rlp_list_to_slices,
(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord rem),Comb[One;One])).
Proof.
unfold lookup_code;rewrite list_slices_lookup.
match goal with |- (if ?test then _ else _)=_ =>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end.
Qed.
Theorem decoded_step_rows_be {F}(s t:state 64 F) hp fp sp ptr rem lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")rem ->
lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
(out=null_child /\arena_pointers t hp fp sp) \/
exists (count:word 64)(entry final:state 64 F),
let next:=heap_next hp(n2w(w2n count*16)) in
mapped entry /\arena_pointers entry next fp sp /\ordered_arenas next fp sp /\
w2n hp+w2n count*16<=w2n next /\
has_word entry(strlit "arr")hp /\bounded_descriptors entry hp (w2n count) lo hi /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")rem /\be entry=be s /\
memory t=memory final /\globals t=globals final /\
((count=n2w 2 /\evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/
(count=n2w 17 /\evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros Map Arena Ord P N Low Fit Cap Run.
unfold function_body in Run;cbn[guestFn__decode_step body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & last & _ & It & ->).
destruct(returned_decl _ _ _ _ _ _ _ It)as(err & finish & _ & Err & ->).
lazymatch type of Err with evaluate(_,?u)=_=>set(start:=u)in * end.
destruct(after_caught_rlp _ _ _ _ start finish _ (proj1 Map) Err)
as(args & body & ls & rt & value & parsed & Args & Look & Parse & Tail).
change(extra.OPT_MMAP(eval start)[Var Local(strlit "p");Var Local(strlit "n")]=Some args)in Args.
unfold start in Args;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args.
rewrite !FLOOKUP_UPDATE,P,N in Args;injection Args as <-.
set(parsed_entry:=set_locals ls(dec_clock start))in Parse.
assert(Fr:Qz97.framed s parsed_entry hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(full_framed _ _ _ _ Look s parsed_entry parsed hp fp sp value Fr Parse)
as(Mapped & Order & (Pointers & (_ & BeP & _) & _)).
destruct(full_slice_endpoint ptr rem value
(guest_full_slice ptr rem body ls rt (dec_clock start) parsed value Map Look Parse)
ltac:(pose proof(w2n_lt hp);lia))
as(tag & data & len & -> & Lo & Hi).
set(before:=set_var(strlit "it")(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem])
(set_locals(locals start)parsed))in Tail.
destruct(before_list _ _ before finish out (proj1 Mapped) Tail)as[(Returned & ->)|List];[left;exact(conj Returned Pointers)|right].
assert(Item:FLOOKUP(locals before)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem]))
by(unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(returned_witness_list_descriptors before finish hp fp sp tag data len rem lo hi out
Mapped Pointers Order Item ltac:(lia) ltac:(lia) Cap List)
as(count & entry & final & M & (Size & Ap & Op & (_ & BeE & _) & _) & Arr & Rows & Keep & Gl & Mem & Choice).
assert(Pe:has_word entry(strlit "p")ptr)
by(unfold has_word;rewrite Keep by discriminate;
unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ne:has_word entry(strlit "n")rem)
by(unfold has_word;rewrite Keep by discriminate;
unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
exists count,entry,final.
assert(BeS:be entry=be s)by(rewrite BeE;unfold before;cbn[set_var set_locals be];rewrite BeP;reflexivity).
exact(conj M(conj Ap(conj Op(conj Size(conj Arr(conj Rows(conj Pe(conj Ne(conj BeS(conj Mem(conj Gl Choice))))))))))).
Qed.
End Qz125d.

Module Qz125e.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qza0 Qz5e Qz61 Qz5f Qz4b Qzc3f Qzc52 Qz99 Qz9b Qz63 Qz46 Qz8d0 Qz3 Qz1 Qz17 Qz8d4 Qz89a Qz8db Qzc01 Qz39b Qz40c Qz1b Qz3c Qz159 Qzdb Qz162 Qz366 Qz5 Qz29f.
Import Parameters.
Import Qza0 Qzb4 Qzc4f Qzc3e Qzc50 Qzc3d Qzc3c Qz5e Qz61 Qz5f Qz4b Qzc3f Qz8d4 Qz89a Qz46 Qz17 Qz40c Qz1 Qz63 Qz49.
Import Qzc53 Qzc54 Qz1257 Qz1248 Qz1258 Qzb55.
Open Scope N_scope.
Local Opaque evaluate.
Theorem ext_resume_cells {F}(s t:state 64 F) hp fp sp top child lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->live_child live child ->
witness_forest s hp lo hi kinds live ->
evaluate(resume_extension,s)=(None,t) ->
let ks:=extended_kind kinds hp extension_block in
let more:=fun n=>live n \/n=hp in
witness_forest t (heap_next hp(n2w 56)) lo hi ks more /\
old_heap_words s t hp /\
(w2n sp<=w2n top ->w2n top+88<=dimword 64 ->memory t(hp+n2w 16)%w=memory s(top+n2w 56)%w) /\
memory t(hp+n2w 48)%w=panSem.Word child.
Proof.
intros M Arena Order Top Child Live Forest Run ks more.
destruct(seq_done _ _ _ _ Run)as(u & Guard & Rest).
pose proof(mpt_fail_guard _ _ s u (proj1 M)Guard)as ->.
destruct(normal_decl _ _ _ _ _ _ Rest)as(ck & z & _ & Tail & ->).
set(start:=set_var(strlit "ck")ck s)in Tail.
destruct(seq_done _ _ _ _ Tail)as(v & Check & Build).
pose proof(mpt_fail_guard _ _ start v (proj1 M)Check)as ->.
destruct(normal_bind _ _ _ _ _ _ _ Build)as(args & pc & ls & rt & value & alloc & y & A & L & Call & Finish & ->).
assert(R:has_word start(strlit "result")child).
{ unfold start;exact(bind_other s (strlit "ck") ck (strlit "result") child ltac:(discriminate) Child). }
change(extra.OPT_MMAP(eval start)
[panLang.Load One(increment top_key(n2w 64));panLang.Load One(increment top_key(n2w 72));
Var Local(strlit "result")]=Some args)in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval start(panLang.Load One(increment top_key(n2w 64))))as[p|]eqn:P;[|discriminate A].
destruct(eval start(panLang.Load One(increment top_key(n2w 72))))as[q|]eqn:Q;[|discriminate A].
destruct(scalar_load_word _ _ _ P)as(nib & ->).
destruct(scalar_load_word _ _ _ Q)as(len & ->).
cbn [eval option.OPTION_BIND]in A;rewrite R in A;injection A as <-.
change(lookup_code (code s) (strlit "node_new_ext")[ValWord nib;ValWord len;ValWord child]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite (proj1 M),ext_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _ (dec_clock start))in Call.
assert(Nib:has_word callee(strlit "nib")nib).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nib")=Some(ValWord nib)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:has_word callee(strlit "nlen")len).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nlen")=Some(ValWord len)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Ch:has_word callee(strlit "child")child).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "child")=Some(ValWord child)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(fresh_extension_witness_forest callee alloc hp fp sp nib len child value lo hi kinds live
M Arena Order Nib Len Ch Live Forest Call)as((-> & Room & Lim & _ & Keep) & Allocated).
destruct(extension_publishes_child callee alloc hp nib len child (ValWord hp)(proj1 M)(proj1 Arena)Nib Len Ch Call)as(_ & Link).
set(entry:=set_var (strlit "ex")(ValWord hp)(set_locals(locals start)alloc))in Finish.
assert(Ex:has_word entry(strlit "ex")hp)by apply bind_same.
assert(T:has_word entry top_key top).
{ unfold entry,start,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
destruct(finish_witness_fields_keep_forest entry y (strlit "ex") (heap_next hp(n2w 56)) hp
top lo hi ks more Ex T (or_intror eq_refl) Allocated Finish)as(End & _ & Bound).
assert(HSp:w2n(heap_next hp(n2w 56))<=w2n sp)by(destruct Order as(_ & _ & C & D & _);change(w2n heap_limit)with scratchStart in Lim;lia).
split;[exact End|split;[|split]].
2:{ intros Low High.
assert(T56:w2n(top+n2w 56)%w=w2n top+56)by(apply frame_slot_offset;lia).
pose proof(w2n_lt(heap_next hp(n2w 56))).
change(memory y(hp+n2w 16)%w=memory s(top+n2w 56)%w).
rewrite(finish_fields_len entry y(strlit "ex")hp top Ex T).
- change(memory alloc(top+n2w 56)%w=memory s(top+n2w 56)%w);rewrite Keep;[reflexivity|right;rewrite T56;lia].
- intro E;apply(f_equal w2n)in E;rewrite T56,frame_slot_offset in E by lia;lia.
- exact Finish. }
2:{ change(memory y(hp+n2w 48)%w=panSem.Word child);rewrite Bound;[exact Link| |];
intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt(heap_next hp(n2w 56)));lia);lia. }
intros a Older;change(memory y a=memory s a).
assert(Away:forall i,0<i<=16 ->a<>(hp+n2w i)%w).
{ intros i Pos Eq;subst a;rewrite frame_slot_offset in Older by(pose proof(w2n_lt(heap_next hp(n2w 56)));lia);lia. }
assert(OldAddr:w2n a<w2n hp)by lia.
rewrite Bound by(apply Away;lia);exact(Keep a (or_introl OldAddr)).
Qed.
Lemma record_brs_live {F}(s:state 64 F) hp lo hi kinds live top frames:
active_witness_records s hp lo hi kinds live top frames ->
forall b,List.In b(record_brs(memory s)top frames) ->live b.
Proof.
revert top;induction frames as[|f rest IH];intros top Act b I;[contradiction|].
destruct Act as(arr & prev & _ & _ & Br & Link & Tail).
cbn[record_brs]in I;rewrite Link in I;cbn[theWord]in I;apply in_app_or in I as[I|I].
- destruct f;[contradiction|].
destruct Br as(br & L & _ & B);rewrite B in I;cbn[theWord]in I;destruct I as[<-|[]];exact L.
- exact(IH prev Tail b I).
Qed.
Theorem ext_state_extras {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(ExtensionFrame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(ExtensionFrame::rest) ->
separated_record_arrays (memory s) top(ExtensionFrame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
w2n end_db<=w2n hp ->
asm_extras s top(ExtensionFrame::rest)0 live kinds hi ->hi<=heapEnd ->
evaluate(resume_extension,s)=(None,t) ->
let next:=heap_next hp(n2w 56) in
let ks:=extended_kind kinds hp extension_block in
let more:=fun node=>live node \/node=hp in
exists parent,
w2n hp<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key parent /\has_word t empty_mode(n2w 0) /\
has_word t(strlit "result")hp /\
witness_chain(memory t)(w2n sp)scratchEnd parent rest /\
witness_forest t next lo hi ks more /\
active_witness_records t next lo hi ks more parent rest /\
separated_record_arrays(memory t)parent rest ks more /\
protected_witness_database t db arr n lo hi end_db /\
witness_range_separated 0 (w2n end_db)ks more /\asm_extras t parent rest 0 more ks hi.
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix DbEnd Asm HiE Run next ks more.
pose proof Chain as ChainC;pose proof Record as RecordC;pose proof Order as(HBase & _ & _ & _ & _ & HAl & _).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(ext_resume_cells s t hp fp sp top child lo hi kinds live
M Arena Order Top Child Live Forest Run)as(New & Kept & Len16 & Link48).
destruct(extension_resume_pops s t hp fp sp top scratchEnd rest 0 M Arena Order Top Mode
Ceiling Chain Run)as(parent & P & Result & Md & Ptr & Ord & Grow & Ch & _).
destruct Chain as(_ & Low & High & _ & saved & Link & Tail).
destruct(extension_resume_footprint s t hp fp sp top saved M Arena Order Top Link Low Run)as(Saved & Above).
assert(Same:parent=saved).
{ unfold has_word in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
subst saved.
destruct Record as(d & prev & _ & _ & _ & Link' & Older).
rewrite Link in Link';injection Link' as Eq;subst prev.
destruct Sep as(_ & prev & _ & Link' & _ & Ranges).
rewrite Link in Link';injection Link' as Eq;subst prev.
assert(OldKinds:forall node,live node ->ks node=kinds node).
{ intros node LiveOld;unfold ks,extended_kind;destruct(decide _)as[->|_];[|reflexivity].
pose proof(proj1(proj1 Forest)hp LiveOld)as Fit.
destruct(kinds hp);cbn[trie_block_bytes]in Fit;lia. }
assert(NewNodes:witness_nodes_added_above(w2n hp)live more).
{ intros node [In| ->];[now left|right;lia]. }
assert(Scratch:forall a,active_witness_record_cell(memory s)parent rest a ->memory t a=memory s a).
{ intros a A;apply Above.
pose proof(active_record_observations_in_scratch parent rest (memory s)(w2n top+88)scratchEnd a
Tail Ceiling A);lia. }
assert(Database:protected_witness_database t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(protected_witness_database_keeps s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;apply Kept;lia. }
assert(Rise:w2n hp<=w2n next)by(unfold next;lia).
exists parent;split;[exact Rise|split;[exact Ptr|split;[exact Ord|]]].
split;[exact P|split;[exact Md|split;[exact Result|split;[exact Ch|split;[exact New|]]]]].
split.
- apply(preserve_active_witness_records s t hp next lo hi kinds live ks more parent rest Older);
[exact Rise|intros node In;exact(conj(or_introl In)(OldKinds node In))|exact Kept|exact Scratch].
- split.
+ exact(old_record_arrays_stay_separated s t hp lo hi kinds live ks more parent rest Older Ranges
NewNodes OldKinds Scratch).
+ split;[exact Database|].
split;[exact(witness_range_survives_allocation 0 (w2n end_db)(w2n hp)kinds live ks more
Prefix DbEnd NewNodes OldKinds)|].
destruct Asm as(XS & RecS & DupS & _).
pose proof(chain_cells_from_frame(memory s)(memory t)(w2n sp)top(ExtensionFrame::rest)ChainC
(fun a A _ _ _=>Above a A))as Cells.
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecT & BrsEq).
assert(LinkT:memory t top=panSem.Word parent)by(destruct Cells as(K0 & _);rewrite K0;exact Link).
pose proof(record_brs_live s hp lo hi kinds live top(ExtensionFrame::rest)RecordC)as BrsLive.
destruct RecS as((w & W & Wb) & _).
assert(BE:record_brs(memory t)parent rest=record_brs(memory s)parent rest)
by(pose proof BrsEq as X;cbn[record_brs app]in X;rewrite LinkT,Link in X;exact X).
split;[|split;[destruct RecT as(_ & RT);rewrite LinkT in RT;exact RT|split]].
* apply(decoded_extras_extend t live kinds hp extension_block(decoded_extras_old s t hp live kinds(proj1 Forest)XS Kept)).
-- intro L;pose proof(proj1(proj1 Forest)hp L);pose proof(trie_minimum_block(kinds hp));lia.
-- exact HAl.
-- apply fresh_cache_domain;[exact HBase|destruct Ord as(_ & OC & _);unfold next in *;lia|exact HAl].
-- rewrite(Len16 Low ltac:(lia)),W;cbn[theWord];lia.
-- rewrite Link48;cbn[theWord];intro EC;subst child;destruct Live as[Z|L];
[change(w2n(n2w 0:word 64))with 0 in HBase;rewrite Z in HBase;change sourceBase with 2701131776 in HBase;cbn in HBase;lia|
pose proof(proj1(proj1 Forest)hp L);pose proof(trie_minimum_block(kinds hp));lia].
* cbn[record_brs app]in DupS;rewrite Link in DupS;cbn[theWord]in DupS;rewrite BE;exact DupS.
* intros _ r R;right;unfold has_word in R,Result;rewrite Result in R;injection R as <-.
intro I;rewrite BE in I.
assert(L:live hp)by(apply(BrsLive hp);cbn[record_brs app];rewrite Link;exact I).
pose proof(proj1(proj1 Forest)hp L);pose proof(trie_minimum_block(kinds hp));lia.
Qed.
End Qz125e.

Module Qz125f.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qzc56 Qz89 Qz9a Qz9c Qz9b Qz61 Qz5f Qz4b Qz5e Qzc55 Qzc57 Qzc3f Qzc34 Qz39b Qz8d4 Qz89a Qzc01 Qz17 Qz65 Qz4d Qz4c Qz46 Qz7f Qzdb Qz60 Qz1b Qz1 Qz159 Qz3c Qz40c Qz58 Qzc3e Qzc3c.

Open Scope N_scope.
Local Opaque evaluate.

Import Qzc58 Qz1257.
Local Lemma advancing_branch_occupancy {F}(s t:state 64 F) top guard:
has_word s top_key top ->
evaluate(If guard (Store(increment top_key(n2w 40))
(Op Add[panLang.Load One(increment top_key(n2w 40));Const(n2w 1)])) Skip,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\
(forall a,a<>(top+n2w 40)%w ->memory t a=memory s a).
Proof.
intros Top Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
destruct(eval s guard)as[[[test]| | ]|];try discriminate Run.
destruct(negb _).
- destruct(stored_value _ _ _ _ Run)as(value & Value).
destruct(addition_inputs _ _ _ _ Value)as(x & y & _ & _ & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ (n2w 40)Top) Value Run)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ Run)as(L & G);exact(conj L(conj G Keep)).
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
Qed.

Theorem advance_branch_len {F}(s t:state 64 F)
(hp fp sp branch top arr:word 64)slot lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s branch_node_key branch ->
has_word s(strlit "i")(n2w slot) ->slot<16 ->
memory s(top+n2w 24)%w=panSem.Word arr ->
bounded_descriptors s arr 17 lo hi ->hi<dimword 64 ->
live branch ->kinds branch=branch_block ->
w2n sp<=w2n top ->w2n top+88<=dimword 64 ->
witness_forest s hp lo hi kinds live ->
evaluate(advance_branch,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
(forall prev,memory s top=panSem.Word prev ->
has_word t top_key (if slot <? 15 then top else prev)) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,witness_branch_value_offset off ->a<>(branch+n2w off)%w) ->
a<>(top+n2w 32)%w ->memory t a=memory s a) /\
(slot=15 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w) /\
(slot<15 ->forall a,a<>(top+n2w 32)%w ->memory t a=memory s a).
Proof.
intros M Arena Order Top Br Idx Index Arr Rows Hi Live Kind Above Room Forest Run.
destruct(seq_done _ _ _ _ Run)as(u & Inc & Test).
destruct(assignment_state _ _ _ _ Inc)as(index & Step & ->).
pose proof(increment_eval s _ _ (n2w 1)Idx)as Add;unfold increment in Add.
rewrite Add,word_add_n2w in Step;injection Step as <-.
set(start:=set_var (strlit "i")(ValWord(n2w(slot+1)))s)in *.
rewrite evaluate_eqn in Test;cbn [evaluate_body eval]in Test.
assert(I:has_word start(strlit "i")(n2w(slot+1)))by apply bind_same.
assert(T:has_word start top_key top)
by(exact(bind_other s (strlit "i")(ValWord(n2w(slot+1)))top_key top ltac:(discriminate) Top)).
assert(B:has_word start branch_node_key branch)
by(exact(bind_other s (strlit "i")(ValWord(n2w(slot+1)))branch_node_key branch ltac:(discriminate)Br)).
rewrite I in Test;cbn [ValWord word_cmp]in Test.
destruct(N.lt_ge_cases slot 15)as[Small|Last].
- assert(Comparison:word_lt(n2w(slot+1):word 64)(n2w 16)=true).
{ apply WORD_LT;left;rewrite !word_msb_w2n,!w2n_n2w.
change((9223372036854775808<=?(slot+1) mod 18446744073709551616)=false /\
(slot+1) mod 18446744073709551616<16).
rewrite N.mod_small by lia;split;[apply N.leb_gt|];lia. }
rewrite Comparison in Test.
destruct(seq_done _ _ _ _ Test)as(v & PutSlot & Finish).
pose proof(increment_eval start _ _ (n2w 32)T)as Addr;unfold increment,top_key in Addr.
destruct(stored_word start v _ (Var Local(strlit "i")) _ _ Addr I PutSlot)as(_ & _ & Keep).
destruct(store_keeps_bindings _ _ _ _ PutSlot)as(L & _).
destruct(seq_done _ _ _ _ Finish)as(z & StepSlot & StepMode).
destruct(assignment_state _ _ _ _ StepSlot)as(new_slot & _ & ->).
destruct(assignment_state _ _ _ _ StepMode)as(new_mode & _ & ->).
assert(Old:forall a,w2n a+8<=w2n hp ->memory v a=memory s a).
{ intros a Fit;apply Keep;intros ->;rewrite frame_slot_offset in Fit by lia.
destruct Order as(_ & Heap & Fp & Sp & _);lia. }
destruct Forest as(Layout & Graph & Values).
split.
+ split;[exact Layout|].
exact(conj(preserve_older_witness_graph _ _ hp _ _ Layout Graph Old)
(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values Old)).
+ split;[|split;[|split;[intro;lia|intros _ a D;exact(Keep a D)]]].
* intros prev _;rewrite(proj2(N.ltb_lt _ _)Small).
unfold has_word,top_key in *;cbn [set_var set_locals locals].
rewrite !FLOOKUP_UPDATE,L;exact T.
* intros a _ _ D;exact(Keep a D).
- assert(slot=15)by lia;subst slot.
change(15+1)with 16 in Test.
change(evaluate(last_slot,start)=(None,t))in Test.
destruct(normal_decl _ _ _ _ _ _ Test)as(src & v & Read & Rest & ->).
rewrite(frame_load_value start top 24 arr src T Arr Read)in Rest.
set(entry:=set_var (strlit "arr2")(ValWord arr)start)in Rest.
assert(A:has_word entry(strlit "arr2")arr)by apply bind_same.
assert(T':has_word entry top_key top)
by(exact(bind_other start (strlit "arr2")(ValWord arr)top_key top ltac:(discriminate)T)).
assert(B':has_word entry branch_node_key branch)
by(exact(bind_other start (strlit "arr2")(ValWord arr)branch_node_key branch ltac:(discriminate)B)).
destruct(last_branch_len entry v hp fp sp arr branch top lo hi kinds live
M Arena Order A Rows Hi B' T' Live Kind Forest Rest)as(End & Parent & Keep & Len).
split;[exact End|].
split;[|split;[|split;[|intro;lia]]].
+ intros prev Link;change(has_word (leave_local start v(strlit "arr2"))top_key prev).
apply leave_word;[discriminate|exact(Parent prev Above Link)].
+ intros a Area Off _;apply Keep;[exact Area|apply Off;now left|apply Off;now right;left|
apply Off;now right;right;left|apply Off;now right;right;right].
+ intros _;change(memory v(branch+n2w 16)%w=memory s(top+n2w 56)%w);exact(Len Above Room).
Qed.
Theorem branch_resume_len {F}(s t:state 64 F)
(hp fp sp branch top child arr:word 64)slot lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->
memory s(top+n2w 16)%w=panSem.Word branch ->
frame_fields(memory s)top(BranchFrame slot) ->
record_descriptor_array s top arr 17 lo hi ->
w2n arr+272<=w2n hp ->
witness_range_separated(w2n arr)(w2n arr+272)kinds live ->
hi<dimword 64 ->live branch ->kinds branch=branch_block ->live_child live child ->
w2n sp<=w2n top ->w2n top+88<=dimword 64 ->
witness_forest s hp lo hi kinds live ->
evaluate(resume_branch,s)=(None,t) ->
witness_forest t hp lo hi kinds live /\
(forall prev,memory s top=panSem.Word prev ->
has_word t top_key (if slot <? 15 then top else prev)) /\
(forall a,w2n a<w2n hp \/w2n sp<=w2n a ->
(forall off,witness_branch_value_offset off ->a<>(branch+n2w off)%w) ->
a<>slot_address branch slot ->
a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->
memory t a=memory s a) /\
memory t(slot_address branch slot)=panSem.Word child /\
(slot=15 ->memory t(branch+n2w 16)%w=memory s(top+n2w 56)%w) /\
(slot<15 ->memory t(branch+n2w 16)%w=memory s(branch+n2w 16)%w).
Proof.
intros M Arena Order Top Child Br (Index & Tag & Cursor) (Arr & Rows)
Extent SeparatedRanges Hi Live Kind Valid Low Upper (Layout & Graph & Values) Run.
assert(Floor:w2n hp<=w2n sp).
{ destruct Order as(_ & Heap & Fp & Sp & _);lia. }
destruct(normal_decl _ _ _ _ _ _ Run)as(b & u & BRead & Body & ->).
rewrite(frame_load_value s top 16 branch b Top Br BRead)in Body.
set(outer:=set_var (strlit "br")(ValWord branch)s)in Body.
assert(T:has_word outer top_key top)
by(exact(bind_other s (strlit "br")(ValWord branch)top_key top ltac:(discriminate)Top)).
destruct(normal_decl _ _ _ _ _ _ Body)as(i & v & Read & Updates & ->).
rewrite(frame_load_value outer top 32 (n2w slot) i T Cursor Read)in Updates.
set(entry:=set_var (strlit "i")(ValWord(n2w slot))outer)in Updates.
assert(Ready:has_word entry top_key top /\has_word entry(strlit "i")(n2w slot) /\
has_word entry branch_node_key branch /\has_word entry(strlit "result")child).
{ unfold entry,outer,has_word,top_key,branch_node_key;cbn [set_var set_locals locals].
rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity. }
destruct Ready as(Te & I & B & Ch).
destruct(seq_done _ _ _ _ Updates)as(linked & PutChild & Rest).
destruct(seq_done _ _ _ _ Rest)as(ready & Occ & Advance).
destruct(evaluated_witness_branch_child entry linked (w2n hp)kinds live branch child slot lo hi
Layout ltac:(pose proof(w2n_lt hp);lia)Graph Values Live Kind Index Valid B I Ch PutChild)
as(Linked & VLinked).
destruct(stored_word entry linked child_address(Var Local(strlit "result")) _ child
(child_address_eval entry branch slot B I)Ch PutChild)as(_ & Stored & KeepChild).
destruct(store_keeps_bindings _ _ _ _ PutChild)as(L & G).
assert(Tl:has_word linked top_key top)by(unfold has_word;rewrite L;exact Te).
destruct(advancing_branch_occupancy linked ready top _ Tl Occ)as(Lr & Gr & KeepOcc).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room.
change(w2n branch+176<=w2n hp)in Room.
unfold slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BranchFits:w2n branch+176<=w2n hp).
{ pose proof(proj1 Layout branch Live)as Room;rewrite Kind in Room;exact Room. }
assert(KeepHeap:forall a,w2n a+8<=w2n hp ->memory ready a=memory linked a).
{ intros a Fit;apply KeepOcc;intros ->;rewrite frame_slot_offset in Fit by lia;lia. }
assert(Forest:witness_forest ready hp lo hi kinds live).
{ split;[exact Layout|].
exact(conj(preserve_older_witness_graph _ _ hp _ _ Layout Linked KeepHeap)
(preserve_older_witness_values _ _ hp lo hi _ _ Layout VLinked KeepHeap)). }
assert(Saved:memory ready(top+n2w 24)%w=panSem.Word arr).
{ rewrite KeepOcc,KeepChild.
- exact Arr.
- change((top+n2w 24)%w<>slot_address branch slot).
intro E;apply(f_equal w2n)in E;rewrite ExactSlot,frame_slot_offset in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
assert(KeepRow:forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+272 ->memory ready a=memory s a).
{ intros a From To;rewrite KeepHeap by lia.
apply KeepChild.
change(a<>(branch+n2w(32+slot*8))%w).
exact(witness_node_word_avoids_range (w2n arr)(w2n arr+272)(w2n hp)kinds live
branch a (32+slot*8) Layout ltac:(pose proof(w2n_lt hp);lia)Live
ltac:(rewrite Kind;cbn [trie_block_bytes];lia)SeparatedRanges From To). }
assert(ReadyRows:bounded_descriptors ready arr 17 lo hi).
{ intros j J;destruct(Rows j J)as(ptr & len & Data & Span).
exists ptr,len;split;[|exact Span].
unfold descriptor in *;rewrite !KeepRow;[exact Data| | | |].
- rewrite(proj2(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj2(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(descriptor_offset arr j 8)),frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(Map:mapped ready)
by(exact(mapped_preserved _ _ _ _ Occ(mapped_preserved _ _ _ _ PutChild M))).
assert(Ptrs:arena_pointers ready hp fp sp)by(unfold arena_pointers;rewrite Gr,G;exact Arena).
assert(Locs:forall k w,has_word entry k w ->has_word ready k w).
{ intros k w W;unfold has_word;rewrite Lr,L;exact W. }
destruct(advance_branch_len ready v hp fp sp branch top arr slot lo hi kinds live
Map Ptrs Order (Locs _ _ Te)(Locs _ _ B)(Locs _ _ I)Index Saved ReadyRows Hi Live Kind
Low Upper Forest Advance)as(End & Parent & Last & LenA & SameA).
split;[exact End|].
split;[|split;[|split;[|split]]].
- intros prev Link.
assert(Link':memory ready top=panSem.Word prev).
{ rewrite KeepOcc,KeepChild.
- exact Link.
- change(top<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot in E;lia.
- intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by lia;lia. }
apply leave_word;[discriminate|apply leave_word;[discriminate|exact(Parent prev Link')]].
- intros a In Off Slot Cursor' Occ'.
change(memory v a=memory s a).
rewrite Last by assumption;rewrite KeepOcc by exact Occ';apply KeepChild;exact Slot.
- change(memory v(slot_address branch slot)=panSem.Word child).
rewrite Last.
+ rewrite KeepOcc;[exact Stored|intro E;apply(f_equal w2n)in E;rewrite ExactSlot,frame_slot_offset in E by lia;lia].
+ left;rewrite ExactSlot;lia.
+ intros off Off E;apply(f_equal w2n)in E;rewrite ExactSlot,frame_slot_offset in E by(pose proof(w2n_lt hp);destruct Off as[->|[->|[->| ->]]];lia).
destruct Off as[->|[->|[->| ->]]];lia.
+ intro E;apply(f_equal w2n)in E;rewrite ExactSlot,frame_slot_offset in E by lia;lia.
- intros S15;change(memory v(branch+n2w 16)%w=memory s(top+n2w 56)%w);rewrite(LenA S15).
rewrite KeepOcc,KeepChild;[reflexivity| |].
+ change((top+n2w 56)%w<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot,frame_slot_offset in E by lia;lia.
+ intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
- intros Small;change(memory v(branch+n2w 16)%w=memory s(branch+n2w 16)%w).
assert(B16:w2n(branch+n2w 16)%w=w2n branch+16)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
rewrite(SameA Small).
+ rewrite KeepOcc,KeepChild;[reflexivity| |].
* change((branch+n2w 16)%w<>slot_address branch slot);intro E;apply(f_equal w2n)in E;rewrite ExactSlot,B16 in E;lia.
* intro E;apply(f_equal w2n)in E;rewrite B16,frame_slot_offset in E by lia;lia.
+ intro E;apply(f_equal w2n)in E;rewrite B16,frame_slot_offset in E by lia;lia.
Qed.
End Qz125f.

Module Qz1260.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qzc58 Qz9e Qz9a Qzc4f Qzc3e Qzc50 Qzc3d Qzc3c Qz5e Qz61 Qz5f Qz4b Qzc3f Qz8d4 Qz89a Qz46 Qz17 Qz40c Qz1.

Open Scope N_scope.

Import Qz125f Qz1258.
Theorem branch_state_extras {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi slot rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(BranchFrame slot::rest) ->
separated_record_arrays (memory s) top(BranchFrame slot::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
hi<=w2n hp ->w2n end_db<=w2n hp ->
asm_extras s top(BranchFrame slot::rest)0 live kinds hi ->(forall n,live n ->n<>n2w 0) ->hi<=heapEnd ->
evaluate(resume_branch,s)=(None,t) ->
exists parent frames mode,
has_word t top_key parent /\has_word t empty_mode(n2w mode) /\
arena_pointers t hp fp sp /\
witness_chain(memory t)(w2n sp)scratchEnd parent frames /\
witness_forest t hp lo hi kinds live /\
active_witness_records t hp lo hi kinds live parent frames /\
separated_record_arrays (memory t) parent frames kinds live /\
protected_witness_database t db arr n lo hi end_db /\
((mode=0 /\exists node,has_word t(strlit "result")node /\live_child live node) \/
(mode=2 /\exists j,frames=BranchFrame j::rest /\has_word t(strlit "slot")(n2w j))) /\
asm_extras t parent frames mode live kinds hi.
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix Hi DatabaseEnd Asm NZ HiE Run.
pose proof Record as (ds & saved & Extent & Desc & (branch & Branch & Kind & Br) & Link & Older).
pose proof Desc as (Ds & _).
pose proof Sep as (ds' & saved' & D & L & Ranges & OlderRanges).
rewrite Ds in D;injection D as Eq;subst ds'.
rewrite Link in L;injection L as Eq;subst saved'.
pose proof Chain as(_ & Low & High & Fields & _).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(HP:w2n hp<=w2n sp)by(destruct Order as(_ & Heap & Fp & Sp & _);lia).
assert(Width:w2n branch+176<=w2n hp).
{ pose proof(proj1(proj1 Forest)branch Branch)as Size;rewrite Kind in Size;exact Size. }
destruct(branch_resume_len s t hp fp sp branch top child ds slot lo hi kinds live
M Arena Order Top Child Br Fields Desc Extent Ranges ltac:(pose proof(w2n_lt hp);lia)
Branch Kind Live Low ltac:(lia) Forest Run)as(New & Parent & Keep & SlotW & L15 & L14).
destruct(branch_step_extras s t hp sp top branch child saved slot rest live kinds hi(proj1 Forest)NZ Branch Kind HP HiE(proj1 Fields)
Chain Br Link Asm Child Keep SlotW L15 L14)as(XT & Cells & BrT & LinkT).
pose proof Asm as(_ & RecS & DupS & _).
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecT & BrsEq).
assert(ExactSlot:w2n(slot_address branch slot)=w2n branch+32+slot*8).
{ unfold slot_address;rewrite frame_slot_offset by(pose proof(w2n_lt hp);destruct Fields;lia);lia. }
assert(OffsetRoom:forall off,witness_branch_value_offset off ->off+8<=trie_block_bytes(kinds branch)).
{ intros off H;unfold witness_branch_value_offset in H;rewrite Kind;cbn [trie_block_bytes].
destruct H as[->|[->|[->| ->]]];lia. }
assert(Writes:forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->witness_node_destination kinds live a).
{ intros a Fit Changed.
destruct(decide(a=slot_address branch slot))as[EqSlot|Other].
- exists branch,(32+slot*8);split;[exact Branch|split;[|exact EqSlot]].
destruct Fields as(Index & _);rewrite Kind;cbn [trie_block_bytes];lia.
- destruct(classical_dec(exists off,witness_branch_value_offset off /\a=(branch+n2w off)%w))
as[(off & Off & Equal)|Outside].
+ exists branch,off;exact(conj Branch(conj(OffsetRoom off Off)Equal)).
+ exfalso;apply Changed,Keep;[left;lia| |exact Other| |].
* intros off Off Eq;apply Outside;exists off;auto.
* intros ->;rewrite frame_slot_offset in Fit by lia;lia.
* intros ->;rewrite frame_slot_offset in Fit by lia;lia. }
assert(Scratch:forall a,active_witness_record_cell(memory s)top(BranchFrame slot::rest)a ->memory t a=memory s a).
{ intros a A.
destruct(active_record_observations_in_scratch top (BranchFrame slot::rest)
(memory s)(w2n sp)scratchEnd a Chain Ceiling A)as(Above & _).
apply Keep;[now right| | | |].
- intros off Off ->;rewrite frame_slot_offset in Above by
(pose proof(OffsetRoom off Off);rewrite Kind in *;cbn [trie_block_bytes]in *;lia).
pose proof(OffsetRoom off Off)as Room;rewrite Kind in Room;cbn [trie_block_bytes]in Room;lia.
- intros ->;rewrite ExactSlot in Above;destruct Fields as(I & _);lia.
- exact(active_record_observations_avoid_metadata _ _ _ _ _ _ _ 32 Chain Ceiling A (or_introl eq_refl)).
- exact(active_record_observations_avoid_metadata _ _ _ _ _ _ _ 40 Chain Ceiling A (or_intror(or_introl eq_refl))). }
destruct(active_records_avoid_witness_writes s t hp lo hi kinds live top (BranchFrame slot::rest)
Record Sep (proj1 Forest)Writes Scratch)as(After & Separated).
assert(Database:protected_witness_database t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(protected_witness_database_keeps s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a ltac:(lia)Changed)as(node & off & In & Space & Eq).
exact(False_rect _(witness_node_word_avoids_range 0 (w2n end_db)(w2n hp)kinds live
node a off (proj1 Forest)ltac:(pose proof(w2n_lt hp);lia)In Space Prefix ltac:(lia)Fit Eq)). }
destruct(resume_branch_decreases s t hp fp sp scratchEnd branch top child slot rest 0
M Arena Order Top Child Mode Br ltac:(lia)Ceiling Chain Run)
as(parent & frames & mode & P & Md & End & Current & _ & Cases).
pose proof(Parent saved Link)as Saved.
assert(ParentEq:parent=(if slot <? 15 then top else saved)).
{ unfold has_word in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
exists parent,frames,mode;split;[exact P|split;[exact Md|split;[exact End|split;[exact Current|split;[exact New|]]]]].
destruct Cases as[(Small & Slot & -> & ->)|(Last & Result & -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in ParentEq;subst parent.
split;[exact(advance_owned_branch_record _ _ _ _ _ _ _ _ slot (slot+1) After)|].
split;[exact Separated|split;[exact Database|split;[right;split;[reflexivity|exists(slot+1);auto]|]]].
split;[exact XT|split;[exact RecT|split;[|intro E;discriminate E]]].
change(NoDup(record_brs(memory t)top(BranchFrame slot::rest)));rewrite BrsEq;exact DupS.
- assert(LtFalse:(slot <? 15)=false)by(apply N.ltb_ge;lia).
rewrite LtFalse in ParentEq;subst parent.
destruct After as(_ & older & _ & _ & _ & Stored & Tail).
assert(Link':memory t top=panSem.Word saved)by(rewrite Scratch;[exact Link|now left]).
rewrite Link' in Stored;injection Stored as Eq;subst older.
destruct Separated as(_ & older & _ & Stored & _ & TailRanges).
rewrite Link' in Stored;injection Stored as Eq;subst older.
split;[exact Tail|split;[exact TailRanges|split;[exact Database|split;[left;split;[reflexivity|]|]]]].
+ exists branch;split;[exact Result|now right].
+ rewrite <-BrsEq in DupS;cbn[record_brs app]in DupS;rewrite BrT,LinkT in DupS;cbn[theWord]in DupS.
apply NoDup_cons_iff in DupS as(Out & DupT).
destruct RecT as(_ & RT);rewrite LinkT in RT;cbn[theWord]in RT.
split;[exact XT|split;[exact RT|split;[exact DupT|]]].
intros _ r R;right;unfold has_word in R,Result;rewrite Result in R;injection R as <-;exact Out.
Qed.
End Qz1260.

Module Qz1261.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz9f Qza0 Qz9a Qzc4e Qzc4f Qzc50 Qzc3e Qzc3d Qz5e Qz5c Qz61 Qz5f Qz4b Qzc3f Qz8d4 Qz89a Qz3c Qz159 Qz1b Qz1 Qz17.
Import finite_map.
Import panSem.
Import Qzc54 Qzc59 Qz61 Qz5f Qz4b Qz5c Qzc3f Qzc4f Qzc3e Qzc50 Qzc3d Qz8d4 Qz89a Qzc4c Qz3c Qz1 Qz3e Qz17 Qz63 Qz49.
Import Qzc51 Qzc5a Qz1248 Qz1258 Qz1260 Qz125e Qzb55 Qz5e Qz8b Qz9f Qzc4e Qz46 Qz40c Qz427 Qz1035.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition resume_dispatch:prog 64:=
match resume_nonempty with Dec _ _ _ (Seq _ p)=>p|_=>Skip end.

Local Lemma resume_dispatch_shape:
resume_dispatch=If (Cmp asm.Equal (panLang.Load One(increment top_key(n2w 8))) (Const(n2w 1)))
resume_extension resume_branch.
Proof. reflexivity. Qed.

Theorem hash_entry_extras {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
evaluate(snd witness_loop,s)=(None,t) ->
exists entry last,
evaluate(selected_resume frame,entry)=(None,last) /\t=leave_local s last(strlit "hash") /\
mapped entry /\arena_pointers entry hp fp sp /\
witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest) /\
witness_forest entry hp lo hi kinds live /\
active_witness_records entry hp lo hi kinds live top(frame::rest) /\
separated_record_arrays (memory entry) top(frame::rest) kinds live /\
protected_witness_database entry db arr n lo hi end_db /\
(forall key w,key<>strlit "hash" ->has_word s key w ->has_word entry key w) /\
(forall a,memory entry a<>memory s a ->exists node,live node /\a=(node+n2w 24)%w) /\
unchanged_above s entry(w2n sp).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Records Separated Db Disjoint Run.
rewrite(enter_resume s top Mode Top (proj1 Chain))in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(hash & last & _ & Body & ->).
set(start:=set_var (strlit "hash")hash s)in Body.
destruct(seq_done _ _ _ _ Body)as(entry & Store & Dispatch).
assert(S:forall key w,key<>strlit "hash" ->has_word s key w ->has_word start key w).
{ intros key w Ne W;unfold start;apply bind_other;[congruence|exact W]. }
destruct(witness_resume_hash_keeps_forest start entry hp child lo hi kinds live Forest Live
(S (strlit "result")child ltac:(discriminate)Child) Store)as(New & G & L & Writes).
assert(HeadBound:w2n child+32<=w2n sp).
{ destruct Order as(Base & Heap & Fp & Sp & _).
change(2701131776<=w2n hp)in Base.
pose proof(live_child_header_bound kinds live hp child ltac:(lia)(proj1 Forest)Live);lia. }
destruct(hash_store_effect start entry child sp
(S (strlit "result")child ltac:(discriminate)Child) HeadBound Store)
as(_ & _ & Above).
assert(Locs:forall key w,key<>strlit "hash" ->has_word s key w ->has_word entry key w).
{ intros key w Ne W;unfold has_word;rewrite L;exact(S key w Ne W). }
assert(T:has_word entry top_key top)by exact(Locs top_key top ltac:(discriminate)Top).
assert(Limit:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Ch:witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest)).
{ apply(witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a (Low & _);apply Above,Low. }
assert(NewWrites:forall a,memory entry a<>memory s a ->witness_node_destination kinds live a).
{ intros a Changed;destruct(Writes a Changed)as(node & In & At).
exists node,24;split;[exact In|split;[|exact At]].
destruct(kinds node);cbn[trie_block_bytes];lia. }
destruct(active_records_avoid_witness_writes s entry hp lo hi kinds live top(frame::rest)
Records Separated (proj1 Forest)(fun a _=>NewWrites a))as(NewRecords & NewSeparated).
{ intros a A;apply Above.
pose proof(active_record_observations_in_scratch top(frame::rest)(memory s)(w2n sp)scratchEnd
a Chain Limit A);lia. }
assert(FinalDb:protected_witness_database entry db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dom & _ & Endian & _).
exact(witness_database_survives_node_writes s entry db arr n lo hi end_db
(w2n hp)kinds live Db (proj1 Forest)ltac:(pose proof(w2n_lt hp);lia) Disjoint Dom Endian NewWrites). }
assert(Arm:evaluate(selected_resume frame,entry)=(None,last)).
{ change(evaluate(resume_dispatch,entry)=(None,last))in Dispatch.
rewrite resume_dispatch_shape in Dispatch.
destruct Ch as(_ & _ & _ & Fields & _).
destruct frame;[eapply extension_kind_dispatch|eapply branch_kind_dispatch];
[exact T|exact Fields|exact Dispatch|exact T|exact(proj1(proj2 Fields))|exact Dispatch]. }
exists entry,last;split;[exact Arm|split;[reflexivity|]].
split;[exact(mapped_preserved _ _ _ _ Store M)|split;[unfold arena_pointers;rewrite G;exact Arena|]].
exact(conj Ch(conj New(conj NewRecords(conj NewSeparated(conj FinalDb(conj Locs(conj Writes Above))))))).
Qed.
Lemma extras_hash_writes {F}(s e:state 64 F)(hp:word 64) live kinds:trie_blocks(w2n hp)live kinds ->decoded_extras s live kinds ->
(forall a,memory e a<>memory s a ->exists node,live node /\a=(node+n2w 24)%w) ->decoded_extras e live kinds.
Proof.
intros Blocks(Cache & Edges) W;pose proof(w2n_lt hp)as HpL.
assert(Keep:forall n o,live n ->o+8<=trie_block_bytes(kinds n) ->o<>24 ->memory e(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Fit O;destruct(decide(memory e(n+n2w o)%w=memory s(n+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
destruct(W _ Ch)as(m & Im & Eq);destruct(decide(n=m))as[->|Ne].
- pose proof(proj1 Blocks m Im);pose proof(trie_minimum_block(kinds m));apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
- exact(block_words_differ hp n m live kinds o 24 Blocks In Im Ne Fit ltac:(pose proof(trie_minimum_block(kinds m));lia) Eq). }
split.
- intros n In;destruct(Cache n In)as(Al & Dom & Len);split;[exact Al|split;[exact Dom|]].
rewrite Keep by(first[exact In|pose proof(trie_minimum_block(kinds n));lia|lia]);exact Len.
- intros n In;pose proof(Edges n In)as E;destruct(kinds n)eqn:K;try exact E.
+ rewrite Keep by(first[exact In|rewrite K;cbn[trie_block_bytes];lia|lia]);exact E.
+ intros j J;unfold slot_at,slot_address;rewrite Keep by(first[exact In|rewrite K;cbn[trie_block_bytes];lia|lia]);exact(E j J).
Qed.
Lemma asm_transfer {F}(s t:state 64 F) top frames mode live kinds hi:asm_extras s top frames mode live kinds hi ->
memory t=memory s ->(mode=0 ->forall r,has_word t(strlit "result")r ->has_word s(strlit "result")r) ->
asm_extras t top frames mode live kinds hi.
Proof.
intros(X & R & D & Res) Mem H;unfold asm_extras,decoded_extras,witness_edges,slot_at in *;rewrite Mem.
split;[exact X|split;[exact R|split;[exact D|]]].
intros Z r Rt;exact(Res Z r(H Z r Rt)).
Qed.
End Qz1261.

Module Qz1262.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz5e Qz46 Qz90e Qz908 Qz895 Qz8d4.
Open Scope N_scope.
(* Lower bounds on the nibble cells of stored path keys and of the extension records' keys, kept through the decoder. *)
Lemma nibble_cells_floor(key len:word 64) lo a:lo mod 8=0 ->lo<=w2n key ->w2n key+w2n len<dimword 64 ->
nibble_cells key(w2n len)a ->lo<=w2n a.
Proof.
intros Al Lo Fit(i & I & ->).
unfold byte_align;rewrite w2n_align;change(lo<=w2n(key+n2w i)%w/8*8).
rewrite frame_slot_offset by lia.
pose proof(N.div_mod lo 8 ltac:(discriminate)).
assert(lo/8<=(w2n key+i)/8)by(apply N.Div0.div_le_mono;lia).
nia.
Qed.
Lemma old_cells_survive {F}(s t:state 64 F)(hp:word 64) lo(live:word 64->Prop)(kinds ks:word 64->trie_block_kind):
path_cells_above s lo live kinds ->trie_blocks(w2n hp)live kinds ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,live n ->ks n=kinds n) ->
forall n,live n ->path_block(ks n) ->forall key len,memory t(n+n2w 32)%w=Word key ->memory t(n+n2w 40)%w=Word len ->
forall a,nibble_cells key(w2n len)a ->lo<=w2n a.
Proof.
intros Above Blocks Old Same n In Pb key len K L.
rewrite Same in Pb by exact In.
pose proof(proj1 Blocks n In)as Fit;pose proof(w2n_lt hp)as HpL.
assert(Big:56<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
assert(O32:w2n(n+n2w 32)%w=w2n n+32)by(apply frame_slot_offset;lia).
assert(O40:w2n(n+n2w 40)%w=w2n n+40)by(apply frame_slot_offset;lia).
rewrite Old in K by lia;rewrite Old in L by lia.
exact(Above n In Pb key len K L).
Qed.
Fixpoint record_above {F}(s:state 64 F)(top:word 64)(frames:list witness_frame)(lo:N):Prop:=
match frames with []=>True |f::rest=>
(f=ExtensionFrame ->forall key len,memory s(top+n2w 64)%w=panSem.Word key ->memory s(top+n2w 72)%w=panSem.Word len ->
forall a,nibble_cells key(w2n len)a ->lo<=w2n a) /\
record_above s(theWord(memory s top))rest lo end.
Lemma record_above_keep {F}(s t:state 64 F) lo top frames bound:
witness_chain(memory s)lo scratchEnd top frames ->record_above s top frames bound ->
(forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a) ->
record_above t top frames bound.
Proof.
revert top lo;induction frames as[|f rest IH];intros top lo Ch RA Keep;[exact Logic.I|].
destruct Ch as(_ & Lo & Hi & _ & prev & Link & Tail);destruct RA as(Head & RR).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Nq:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)
by(intros o p O P Dq E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Nz:forall p,0<p<88 ->top<>(top+n2w p)%w)
by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(K0:memory t top=memory s top)by(apply Keep;[lia|apply Nz;lia|apply Nz;lia|apply Nz;lia]).
assert(KO:forall o,o<88 ->o<>32 ->o<>40 ->o<>80 ->memory t(top+n2w o)%w=memory s(top+n2w o)%w)
by(intros o O A B C;apply Keep;[rewrite Off;lia|apply Nq;lia|apply Nq;lia|apply Nq;lia]).
cbn[record_above];split.
- intros E key len K L;rewrite KO in K,L by lia;exact(Head E key len K L).
- rewrite K0,Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
apply(IH prev(w2n top+88)Tail RR);intros a A _ _ _;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia.
Qed.


Lemma cells_above_lower {F}(s:state 64 F) b1 b2(live:word 64->Prop) kinds:b1<=b2 ->path_cells_above s b2 live kinds ->path_cells_above s b1 live kinds.
Proof. intros Le Ab n In Pb key len K L a A;pose proof(Ab n In Pb key len K L a A);lia. Qed.
End Qz1262.

Module Qz1263.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qza0 Qz5e Qz61 Qz5f Qz4b Qzc3f Qzc52 Qz99 Qz9b Qz63 Qz46 Qz8d0 Qz3 Qz1 Qz17 Qz8d4 Qz89a Qz8db Qzc01 Qz39b Qz40c Qz1b Qz3c Qz159 Qzdb Qz162 Qz366 Qz5 Qz29f.
Import Parameters.
Import Qza0 Qzb4 Qzc4f Qzc3e Qzc50 Qzc3d Qzc3c Qz46 Qz17 Qz40c Qz1 Qz63 Qz49.
Import Qzc53 Qzc54 Qz1257 Qz1248 Qz1258 Qzb55.
Import Qz125d Qz909 Qz87c Qz895 Qz125b Qz337 Qz36c Qz8b Qz125e Qz1037 Qz54c Qz6be Qz6bc.
Import Qzc58 Qz9e Qz9a Qz1260 Qz1261 Qz125f.
Import Qz1262 Qz90e Qz908.
Open Scope N_scope.
Local Opaque evaluate.
(* Key slices of the active extension records: an extension record keeps its key pointer at +64 and its length at
   +72; the slice is empty or a nibble slice below the floor, disjoint from the live node cells. *)
Fixpoint record_paths {F}(s:state 64 F)(top:word 64)(frames:list witness_frame)(floor:N)(live:word 64->Prop) kinds:Prop:=
match frames with []=>True |f::rest=>
(f=ExtensionFrame ->exists key len,memory s(top+n2w 64)%w=panSem.Word key /\memory s(top+n2w 72)%w=panSem.Word len /\
(len=n2w 0 \/nibble_slice s key len floor) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds)) /\
record_paths s(theWord(memory s top))rest floor live kinds end.
Lemma slice_survives {F}(s t:state 64 F)(hp next key len:word 64) live kinds more ks:
aligned 3 hp ->w2n hp<=w2n next ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
(len=n2w 0 \/nibble_slice s key len(w2n hp)) ->disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds) ->
(len=n2w 0 \/nibble_slice t key len(w2n next)) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell more ks).
Proof.
intros Al Grow D Be Old Fresh Same Sl Dj;pose proof(w2n_lt hp)as HL;split.
- destruct Sl as[Z|(Kf & Pre)];[now left|right].
split;[lia|].
apply(nibble_prefix_frame s t key(w2n len)hp D Be Old Kf Al);[pose proof(w2n_lt len);lia|lia|exact Pre].
- intros x Cx(m & Im & Lo & Hi).
destruct(Fresh m Im)as[Om|Nm].
+ apply(Dj x Cx);exists m;split;[exact Om|rewrite <-(Same m Om);lia].
+ destruct Cx as(i & I & ->).
destruct Sl as[Z|(Kf & _)];[subst len;change(w2n(n2w 0:word 64))with 0 in I;lia|].
rewrite byte_align_w2n in Lo.
assert(Pk:w2n(key+n2w i)%w=w2n key+i)by(apply frame_slot_offset;pose proof(w2n_lt len);lia).
rewrite Pk in Lo;pose proof(N.mul_div_le(w2n key+i)8 ltac:(discriminate));lia.
Qed.
Lemma record_paths_survive {F}(s t:state 64 F)(hp next:word 64) lo top frames live kinds more ks:
witness_chain(memory s)lo scratchEnd top frames ->
record_paths s top frames(w2n hp)live kinds ->aligned 3 hp ->w2n hp<=w2n next ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
(forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a) ->
record_paths t top frames(w2n next)more ks.
Proof.
intros Ch RP Al Grow D Be Old Fresh Same Keep.
revert top lo Ch RP Keep;induction frames as[|f rest IH];intros top lo Ch RP Keep;[exact Logic.I|].
destruct Ch as(_ & Lo & Hi & _ & prev & Link & Tail);destruct RP as(Head & RR).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Nq:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)
by(intros o p O P Dq E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Nz:forall p,0<p<88 ->top<>(top+n2w p)%w)
by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(K0:memory t top=memory s top)by(apply Keep;[lia|apply Nz;lia|apply Nz;lia|apply Nz;lia]).
assert(KO:forall o,o<88 ->o<>32 ->o<>40 ->o<>80 ->memory t(top+n2w o)%w=memory s(top+n2w o)%w)
by(intros o O A B C;apply Keep;[rewrite Off;lia|apply Nq;lia|apply Nq;lia|apply Nq;lia]).
cbn[record_paths];split.
- intros E;destruct(Head E)as(key & len & P & L & Sl & Dj).
destruct(slice_survives s t hp next key len live kinds more ks Al Grow D Be Old Fresh Same Sl Dj)as(Sl' & Dj').
exists key,len;split;[rewrite KO;[exact P|lia..]|split;[rewrite KO;[exact L|lia..]|split;[exact Sl'|exact Dj']]].
- rewrite K0,Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
apply(IH prev(w2n top+88)Tail RR);intros a A _ _ _;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia.
Qed.
(* The extension built on resume takes its key pointer and length from the record's +64/+72. *)
Theorem ext_resume_keys {F}(s t:state 64 F) hp fp sp top child lo hi kinds live key len:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->live_child live child ->
witness_forest s hp lo hi kinds live ->
memory s(top+n2w 64)%w=panSem.Word key ->memory s(top+n2w 72)%w=panSem.Word len ->
evaluate(resume_extension,s)=(None,t) ->
memory t(hp+n2w 32)%w=panSem.Word key /\memory t(hp+n2w 40)%w=panSem.Word len.
Proof.
intros M Arena Order Top Child Live Forest K64 K72 Run.
destruct(seq_done _ _ _ _ Run)as(u & Guard & Rest).
pose proof(mpt_fail_guard _ _ s u (proj1 M)Guard)as ->.
destruct(normal_decl _ _ _ _ _ _ Rest)as(ck & z & _ & Tail & ->).
set(start:=set_var(strlit "ck")ck s)in Tail.
destruct(seq_done _ _ _ _ Tail)as(v & Check & Build).
pose proof(mpt_fail_guard _ _ start v (proj1 M)Check)as ->.
destruct(normal_bind _ _ _ _ _ _ _ Build)as(args & pc & ls & rt & value & alloc & y & A & L & Call & Finish & ->).
assert(R:has_word start(strlit "result")child).
{ unfold start;exact(bind_other s (strlit "ck") ck (strlit "result") child ltac:(discriminate) Child). }
assert(TS:has_word start top_key top).
{ unfold start;exact(bind_other s (strlit "ck") ck top_key top ltac:(discriminate) Top). }
change(extra.OPT_MMAP(eval start)
[panLang.Load One(increment top_key(n2w 64));panLang.Load One(increment top_key(n2w 72));
Var Local(strlit "result")]=Some args)in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval start(panLang.Load One(increment top_key(n2w 64))))as[p|]eqn:P;[|discriminate A].
destruct(eval start(panLang.Load One(increment top_key(n2w 72))))as[q|]eqn:Q;[|discriminate A].
destruct(load_scalar_word start(increment top_key(n2w 64))(top+n2w 64)%w _(increment_eval start top_key top(n2w 64)TS)P)as(nib & -> & Pn).
destruct(load_scalar_word start(increment top_key(n2w 72))(top+n2w 72)%w _(increment_eval start top_key top(n2w 72)TS)Q)as(nl & -> & Qn).
change(memory s(top+n2w 64)%w=panSem.Word nib)in Pn;change(memory s(top+n2w 72)%w=panSem.Word nl)in Qn.
rewrite K64 in Pn;injection Pn as <-;rewrite K72 in Qn;injection Qn as <-.
cbn [eval option.OPTION_BIND]in A;rewrite R in A;injection A as <-.
change(lookup_code (code s) (strlit "node_new_ext")[ValWord key;ValWord len;ValWord child]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite (proj1 M),ext_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _ (dec_clock start))in Call.
assert(Nib:has_word callee(strlit "nib")key).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord key) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nib")=Some(ValWord key)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:has_word callee(strlit "nlen")len).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord key) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nlen")=Some(ValWord len)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Ch:has_word callee(strlit "child")child).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord key) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "child")=Some(ValWord child)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(fresh_extension_witness_forest callee alloc hp fp sp key len child value lo hi kinds live
M Arena Order Nib Len Ch Live Forest Call)as((-> & Room & Lim & _ & Keep) & Allocated).
destruct(new_extension_fields callee alloc key len child(ValWord hp)(proj1 M)Nib Len Ch Call)
as(q & Eq & _ & F32 & F40 & _).
injection Eq as <-.
set(entry:=set_var (strlit "ex")(ValWord hp)(set_locals(locals start)alloc))in Finish.
assert(Ex:has_word entry(strlit "ex")hp)by apply bind_same.
assert(T:has_word entry top_key top).
{ unfold entry,start,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
destruct(finish_witness_fields_keep_forest entry y (strlit "ex") (heap_next hp(n2w 56)) hp
top lo hi(extended_kind kinds hp extension_block)(fun n=>live n \/n=hp) Ex T (or_intror eq_refl) Allocated Finish)as(_ & _ & Bound).
pose proof(w2n_lt(heap_next hp(n2w 56))).
change(memory y(hp+n2w 32)%w=panSem.Word key /\memory y(hp+n2w 40)%w=panSem.Word len).
split;rewrite Bound;
first[exact F32|exact F40|intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia].
Qed.
(* Extension resume: the old path nodes survive, the new extension takes the head record's key slice, and the
   remaining records keep theirs at the new floor. *)
Theorem ext_state_paths {F}(s t:state 64 F)(hp fp sp top child:word 64) lo hi rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(ExtensionFrame::rest) ->
witness_forest s hp lo hi kinds live ->
separated_graph_paths s(w2n hp)live kinds ->record_paths s top(ExtensionFrame::rest)(w2n hp)live kinds ->
evaluate(resume_extension,s)=(None,t) ->
let next:=heap_next hp(n2w 56) in
let ks:=extended_kind kinds hp extension_block in
let more:=fun node=>live node \/node=hp in
separated_graph_paths t(w2n next)more ks /\record_paths t(theWord(memory s top))rest(w2n next)more ks /\
(forall L,path_cells_above s L live kinds ->record_above s top(ExtensionFrame::rest)L ->
path_cells_above t L more ks /\record_above t(theWord(memory s top))rest L).
Proof.
intros M Arena Order Top Child Live Chain Forest Paths Recs Run next ks more.
pose proof Order as(HBase & _ & _ & _ & _ & HAl & _).
destruct(ext_resume_cells s t hp fp sp top child lo hi kinds live
M Arena Order Top Child Live Forest Run)as(New & Kept & _ & _).
pose proof Chain as(_ & Low & High & _ & saved & Link & Tail).
destruct(extension_resume_footprint s t hp fp sp top saved M Arena Order Top Link Low Run)as(_ & Above).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
destruct Recs as(Head & RecRest);destruct(Head eq_refl)as(key & len & K64 & K72 & Sl & Dj).
destruct(ext_resume_keys s t hp fp sp top child lo hi kinds live key len
M Arena Order Top Child Live Forest K64 K72 Run)as(N32 & N40).
assert(OldKinds:forall node,live node ->ks node=kinds node).
{ intros node LiveOld;unfold ks,extended_kind;destruct(decide _)as[->|_];[|reflexivity].
pose proof(proj1(proj1 Forest)hp LiveOld)as Fit.
destruct(kinds hp);cbn[trie_block_bytes]in Fit;lia. }
assert(Rise:w2n hp<=w2n next)by(pose proof(proj1(proj1 New)hp(or_intror eq_refl));unfold next;lia).
assert(Fresh:forall n,more n ->live n \/w2n hp<=w2n n)by(intros n[In| ->];[now left|right;lia]).
split;[|split].
- intros n[In| ->]Pb.
+ exact(old_paths_survive s t hp next live kinds more ks Paths(proj1 Forest)HAl Rise Dom Endian Kept Fresh OldKinds n In Pb).
+ destruct(slice_survives s t hp next key len live kinds more ks HAl Rise Dom Endian Kept Fresh OldKinds Sl Dj)as(Sl' & Dj').
exists key,len;split;[exact N32|split;[exact N40|split;[exact Sl'|exact Dj']]].
- rewrite Link;cbn[theWord];rewrite Link in RecRest;cbn[theWord]in RecRest.
apply(record_paths_survive s t hp next(w2n top+88)saved rest live kinds more ks Tail RecRest HAl Rise Dom Endian Kept Fresh OldKinds).
intros a A _ _ _;apply Above;lia.
- intros L Ab RA;destruct RA as(RH & RR);split.
+ intros n[In| ->]Pb kx lx Kx Lx ax Ax.
* exact(old_cells_survive s t hp L live kinds ks Ab(proj1 Forest)Kept OldKinds n In Pb kx lx Kx Lx ax Ax).
* rewrite N32 in Kx;injection Kx as <-;rewrite N40 in Lx;injection Lx as <-;exact(RH eq_refl key len K64 K72 ax Ax).
+ rewrite Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
exact(record_above_keep s t(w2n top+88)saved rest L Tail RR(fun a A _ _ _=>ltac:(apply Above;lia))).
Qed.
(* Writes confined to live node cells or to the area above the floor keep the slices below the floor. *)
Lemma slice_writes {F}(s t:state 64 F)(key len:word 64) floor live kinds:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->live_node_cell live kinds a \/floor<=w2n a) ->
(len=n2w 0 \/nibble_slice s key len floor) ->disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds) ->
len=n2w 0 \/nibble_slice t key len floor.
Proof.
intros Cap D Be W[Z|(Fit & Bytes)]Dj;[now left|right].
set(writes:=fun a=>memory t a<>memory s a).
assert(Within:writes_within writes(memory s)(memory t)).
{ intros a Na;destruct(decide(memory t a=memory s a))as[E|E];[exact E|exfalso;exact(Na E)]. }
assert(Sep:disjoint_cells(nibble_cells key(w2n len))writes).
{ intros a C Wa;destruct(W a Wa)as[L|Hi];[exact(Dj a C L)|pose proof(nibble_cells_below key len floor a Fit Cap C);lia]. }
pose proof(heap_frame(nibble_assertion(memaddrs s)(be s)key(w2n len))writes(memory s)(memory t)Within Sep Bytes)as Framed.
split;[exact Fit|].
intros i In;destruct(Framed i In)as(w & Word & Small);exists w;split;[unfold loaded_byte;rewrite D,Be;exact Word|exact Small].
Qed.
Lemma paths_writes {F}(s t:state 64 F) floor live kinds:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->live_node_cell live kinds a \/floor<=w2n a) ->
(forall n,live n ->path_block(kinds n) ->memory t(n+n2w 32)%w=memory s(n+n2w 32)%w /\memory t(n+n2w 40)%w=memory s(n+n2w 40)%w) ->
separated_graph_paths s floor live kinds ->separated_graph_paths t floor live kinds.
Proof.
intros Cap D Be W H Sep n In Pb;destruct(Sep n In Pb)as(key & len & P & L & Sl & Dj);destruct(H n In Pb)as(H32 & H40).
exists key,len;rewrite H32,H40;split;[exact P|split;[exact L|split;[exact(slice_writes s t key len floor live kinds Cap D Be W Sl Dj)|exact Dj]]].
Qed.
Lemma record_paths_writes {F}(s t:state 64 F) lo top frames floor live kinds:
witness_chain(memory s)lo scratchEnd top frames ->floor<dimword 64 ->
record_paths s top frames floor live kinds ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->live_node_cell live kinds a \/floor<=w2n a) ->
(forall a,lo<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a) ->
record_paths t top frames floor live kinds.
Proof.
intros Ch Cap RP D Be W Keep.
revert top lo Ch RP Keep;induction frames as[|f rest IH];intros top lo Ch RP Keep;[exact Logic.I|].
destruct Ch as(_ & Lo & Hi & _ & prev & Link & Tail);destruct RP as(Head & RR).
assert(Off:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Nq:forall o p,o<88 ->p<88 ->o<>p ->(top+n2w o)%w<>(top+n2w p)%w)
by(intros o p O P Dq E;apply(f_equal w2n)in E;rewrite !Off in E by assumption;lia).
assert(Nz:forall p,0<p<88 ->top<>(top+n2w p)%w)
by(intros p P E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(K0:memory t top=memory s top)by(apply Keep;[lia|apply Nz;lia|apply Nz;lia|apply Nz;lia]).
assert(KO:forall o,o<88 ->o<>32 ->o<>40 ->o<>80 ->memory t(top+n2w o)%w=memory s(top+n2w o)%w)
by(intros o O A B C;apply Keep;[rewrite Off;lia|apply Nq;lia|apply Nq;lia|apply Nq;lia]).
cbn[record_paths];split.
- intros E;destruct(Head E)as(key & len & P & L & Sl & Dj).
exists key,len;split;[rewrite KO;[exact P|lia..]|split;[rewrite KO;[exact L|lia..]|split;[exact(slice_writes s t key len floor live kinds Cap D Be W Sl Dj)|exact Dj]]].
- rewrite K0,Link;cbn[theWord];rewrite Link in RR;cbn[theWord]in RR.
apply(IH prev(w2n top+88)Tail RR);intros a A _ _ _;apply Keep;[lia| | |];intro E;subst a;rewrite Off in A;lia.
Qed.
(* The hash entry writes only cache words at +24 of live nodes. *)
Lemma hash_writes_cells {F}(s e:state 64 F)(hp:word 64) live kinds:trie_blocks(w2n hp)live kinds ->
(forall a,memory e a<>memory s a ->exists node,live node /\a=(node+n2w 24)%w) ->
(forall a,memory e a<>memory s a ->live_node_cell live kinds a \/w2n hp<=w2n a) /\
(forall n,live n ->path_block(kinds n) ->memory e(n+n2w 32)%w=memory s(n+n2w 32)%w /\memory e(n+n2w 40)%w=memory s(n+n2w 40)%w).
Proof.
intros Blocks W;pose proof(w2n_lt hp)as HpL;split.
- intros a Ch;destruct(W a Ch)as(m & Im & ->);left;exists m;split;[exact Im|].
pose proof(proj1 Blocks m Im);pose proof(trie_minimum_block(kinds m));rewrite frame_slot_offset by lia;lia.
- assert(Keep:forall n o,live n ->o+8<=trie_block_bytes(kinds n) ->o<>24 ->memory e(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Fit O;destruct(decide(memory e(n+n2w o)%w=memory s(n+n2w o)%w))as[Same|Ch];[exact Same|exfalso].
destruct(W _ Ch)as(m & Im & Eq);destruct(decide(n=m))as[->|Ne].
+ pose proof(proj1 Blocks m Im);pose proof(trie_minimum_block(kinds m));apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
+ exact(block_words_differ hp n m live kinds o 24 Blocks In Im Ne Fit ltac:(pose proof(trie_minimum_block(kinds m));lia) Eq). }
intros n In Pb;assert(R:48<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Keep;first[exact In|lia].
Qed.
Local Lemma chain_unique_local m lo lo' hi top fs fs':witness_chain m lo hi top fs ->witness_chain m lo' hi top fs' ->fs=fs'.
Proof.
revert top lo lo' fs';induction fs as[|f rest IH];intros top lo lo' fs' A B;destruct fs' as[|g more].
- reflexivity.
- destruct B as(NZ & _);cbn in A;contradiction.
- destruct A as(NZ & _);cbn in B;contradiction.
- destruct A as(_ & _ & _ & Ff & prev & L & Ta);destruct B as(_ & _ & _ & Fg & prev' & L' & Tb).
rewrite L in L';injection L' as <-.
assert(f=g)as ->.
{ destruct f as[|i],g as[|j];cbn in Ff,Fg.
- reflexivity.
- destruct Fg as(_ & T2 & _);rewrite Ff in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(_ & T2 & _);rewrite Fg in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(Ii & _ & Ci);destruct Fg as(Ij & _ & Cj);rewrite Ci in Cj;injection Cj as Cj.
change(dimword 64)with 18446744073709551616 in Cj.
rewrite !N.mod_small in Cj by lia;subst;reflexivity. }
f_equal;exact(IH prev _ _ more Ta Tb).
Qed.
(* Branch resume: the writes stay in the branch's slot/value/cache words, the area above the heap pointer, and the
   head record's cursor cells, so path headers, slices and record key slices are kept. *)
Theorem branch_state_paths {F}(s t:state 64 F)(hp fp sp top child:word 64) lo hi slot rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->has_word s(strlit "result")child ->live_child live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(BranchFrame slot::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(BranchFrame slot::rest) ->
separated_record_arrays (memory s) top(BranchFrame slot::rest) kinds live ->
hi<=w2n hp ->
separated_graph_paths s(w2n hp)live kinds ->record_paths s top(BranchFrame slot::rest)(w2n hp)live kinds ->
evaluate(resume_branch,s)=(None,t) ->
separated_graph_paths t(w2n hp)live kinds /\
(forall L,path_cells_above s L live kinds ->path_cells_above t L live kinds) /\
(forall parent frames,has_word t top_key parent ->witness_chain(memory t)(w2n sp)scratchEnd parent frames ->
record_paths t parent frames(w2n hp)live kinds /\
forall L,record_above s top(BranchFrame slot::rest)L ->record_above t parent frames L).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Hi Paths RecP Run.
pose proof Record as (ds & saved & Extent & Desc & (branch & Branch & Kind & Br) & Link & Older).
pose proof Desc as (Ds & _).
pose proof Sep as (ds' & saved' & D & L & Ranges & OlderRanges).
rewrite Ds in D;injection D as Eq;subst ds'.
rewrite Link in L;injection L as Eq;subst saved'.
pose proof Chain as(_ & Low & High & Fields & _).
pose proof Fields as(Index & _).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(HP:w2n hp<=w2n sp)by(destruct Order as(_ & Heap & Fp & Sp & _);lia).
pose proof(w2n_lt hp)as HpL.
destruct(branch_resume_len s t hp fp sp branch top child ds slot lo hi kinds live
M Arena Order Top Child Br Fields Desc Extent Ranges ltac:(lia)
Branch Kind Live Low ltac:(lia) Forest Run)as(_ & Parent & Keep & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
pose proof(proj1(proj1 Forest)branch Branch)as BFit;rewrite Kind in BFit;cbn[trie_block_bytes]in BFit.
assert(Bo:forall o,o<176 ->w2n(branch+n2w o)%w=w2n branch+o)by(intros o O;apply frame_slot_offset;lia).
assert(To:forall o,o<88 ->w2n(top+n2w o)%w=w2n top+o)
by(intros o O;apply frame_slot_offset;change scratchEnd with 2965299200 in High;change(dimword 64)with 18446744073709551616;lia).
assert(Sl:w2n(slot_address branch slot)=w2n branch+32+slot*8)by(unfold slot_address;rewrite Bo by lia;lia).
assert(Ex:forall a,memory t a<>memory s a ->live_node_cell live kinds a \/w2n hp<=w2n a).
{ intros a Ch;destruct(N.lt_ge_cases(w2n a)(w2n hp))as[Lt|Ge];[|now right].
destruct(decide(a=slot_address branch slot))as[->|Ns].
- left;exists branch;split;[exact Branch|rewrite Kind,Sl;cbn[trie_block_bytes];lia].
- destruct(classical_dec(exists off,witness_branch_value_offset off /\a=(branch+n2w off)%w))as[(off & Off & ->)|Out].
+ left;exists branch;split;[exact Branch|].
rewrite Kind;cbn[trie_block_bytes];rewrite Bo by(destruct Off as[->|[->|[->| ->]]];lia).
destruct Off as[->|[->|[->| ->]]];lia.
+ exfalso;apply Ch,Keep;[left;exact Lt|intros off Off E;apply Out;exists off;auto|exact Ns| |];
intros ->;rewrite To in Lt by lia;lia. }
assert(Other:forall n o,live n ->n<>branch ->o+8<=trie_block_bytes(kinds n) ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Ne Fit;pose proof(proj1(proj1 Forest)n In)as NF.
assert(A:w2n(n+n2w o)%w=w2n n+o)by(apply frame_slot_offset;lia).
apply Keep;[left;lia| |exact(block_words_differ hp n branch live kinds o(32+slot*8)(proj1 Forest)In Branch Ne Fit ltac:(rewrite Kind;cbn[trie_block_bytes];lia))| |].
- intros off Off;apply(block_words_differ hp n branch live kinds o off(proj1 Forest)In Branch Ne Fit).
rewrite Kind;cbn[trie_block_bytes];destruct Off as[->|[->|[->| ->]]];lia.
- intro E;apply(f_equal w2n)in E;rewrite A,To in E by lia;lia.
- intro E;apply(f_equal w2n)in E;rewrite A,To in E by lia;lia. }
assert(Hd:forall n,live n ->path_block(kinds n) ->memory t(n+n2w 32)%w=memory s(n+n2w 32)%w /\memory t(n+n2w 40)%w=memory s(n+n2w 40)%w).
{ intros n In Pb;assert(Ne:n<>branch)by(intros ->;rewrite Kind in Pb;destruct Pb as[E|E];discriminate E).
assert(R:48<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Other;first[exact In|exact Ne|lia]. }
split;[exact(paths_writes s t(w2n hp)live kinds HpL Dom Endian Ex Hd Paths)|].
split;[intros L Ab n In Pb kx lx Kx Lx ax Ax;rewrite(proj1(Hd n In Pb))in Kx;rewrite(proj2(Hd n In Pb))in Lx;exact(Ab n In Pb kx lx Kx Lx ax Ax)|].
assert(KeepR:forall a,w2n sp<=w2n a ->a<>(top+n2w 32)%w ->a<>(top+n2w 40)%w ->a<>(top+n2w 80)%w ->memory t a=memory s a).
{ intros a A N32 N40 _;apply Keep;[right;exact A| |intros ->;rewrite Sl in A;lia|exact N32|exact N40].
intros off Off ->;rewrite Bo in A by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia. }
assert(RT:record_paths t top(BranchFrame slot::rest)(w2n hp)live kinds).
{ apply(record_paths_writes s t(w2n sp)top(BranchFrame slot::rest)(w2n hp)live kinds Chain HpL RecP Dom Endian Ex).
intros a A N32 N40 _;apply Keep;[right;exact A| |intros ->;rewrite Sl in A;lia|exact N32|exact N40].
intros off Off ->;rewrite Bo in A by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia. }
destruct RT as(_ & RT).
assert(LinkT:memory t top=panSem.Word saved).
{ rewrite Keep;[exact Link|right;exact Low| |intros E;apply(f_equal w2n)in E;rewrite Sl in E;lia| |];
[intros off Off E;apply(f_equal w2n)in E;rewrite Bo in E by(destruct Off as[->|[->|[->| ->]]];lia);destruct Off as[->|[->|[->| ->]]];lia|
intro E;apply(f_equal w2n)in E;rewrite To in E by lia;lia..]. }
rewrite LinkT in RT;cbn[theWord]in RT.
assert(RAT:forall L,record_above s top(BranchFrame slot::rest)L ->record_above t saved rest L).
{ intros L RA;destruct(record_above_keep s t(w2n sp)top _ L Chain RA KeepR)as(_ & R2);rewrite LinkT in R2;exact R2. }
destruct(resume_branch_decreases s t hp fp sp scratchEnd branch top child slot rest 0
M Arena Order Top Child Mode Br ltac:(lia)Ceiling Chain Run)
as(parent0 & frames0 & mode & P & _ & _ & Current & _ & Cases).
pose proof(Parent saved Link)as Saved.
intros parent frames Pt Ct.
assert(PE:parent=parent0)by(unfold has_word in Pt,P;rewrite P in Pt;injection Pt as E;exact(eq_sym E)).
subst parent;rewrite(chain_unique_local _ _ _ _ _ _ _ Ct Current).
assert(PS:parent0=(if slot <? 15 then top else saved)).
{ unfold has_word in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
destruct Cases as[(Small & _ & -> & ->)|(Last & _ & -> & ->)].
- rewrite(proj2(N.ltb_lt _ _)Small)in PS;subst parent0.
split;[cbn[record_paths];split;[intro E;discriminate E|rewrite LinkT;exact RT]|].
intros L RA;cbn[record_above];split;[intro E;discriminate E|rewrite LinkT;exact(RAT L RA)].
- assert(LtFalse:(slot <? 15)=false)by(apply N.ltb_ge;lia).
rewrite LtFalse in PS;subst parent0;exact(conj RT RAT).
Qed.
End Qz1263.

Module Qz1264.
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

Import Qz49 Qz2a0.
Import Qz8d5 Qz1249 Qz124a Qz1037 Qz1258 Qzb55 Qzb59 Qz8d4 Qz626 Qz625 Qz3c5 Qz4b Qz40c Qz427 Qzbae Qz162 Qz3ac.
(* A2, first leaf mutation over the actual witness setter predicate: invalidating a live node's caches and
   replacing a live leaf's payload by the setter value keep witness_memory (graph, disjoint values against the
   live blocks, caches, edges, handle/value separation). *)
Lemma node_field_keep(hp n:word 64) live kinds (os:list N)(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->(forall o,List.In o os ->o+8<=trie_block_bytes(kinds n)) ->
(forall a,m' a<>m a ->exists o,List.In o os /\a=(n+n2w o)%w) ->
forall k o,live k ->o+8<=trie_block_bytes(kinds k) ->(k<>n \/~List.In o os) ->m'(k+n2w o)%w=m(k+n2w o)%w.
Proof.
intros Blocks In Os W k o Ik Fit Out.
destruct(decide(m'(k+n2w o)%w=m(k+n2w o)%w))as[E|Ch];[exact E|exfalso].
destruct(W _ Ch)as(o' & I' & Eq).
pose proof(Os o' I')as F';pose proof(w2n_lt hp);pose proof(proj1 Blocks n In);pose proof(proj1 Blocks k Ik).
destruct(decide(k=n))as[->|Ne].
- apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia.
destruct Out as[Ne|No];[exact(Ne eq_refl)|apply No;replace o with o' by lia;exact I'].
- exact(block_words_differ hp k n live kinds o o' Blocks Ik In Ne Fit F' Eq).
Qed.
(* Every structural, value, cache and edge word of a live node is a word at an offset in its block. *)
Lemma structural_offset kinds live a:structural_cell kinds live a ->
exists k o,live k /\a=(k+n2w o)%w /\o+8<=trie_block_bytes(kinds k) /\(o=0 \/(kinds k=extension_block /\o=48) \/(kinds k=branch_block /\32<=o)).
Proof.
intros(k & Ik & Edge);exists k.
destruct Edge as[->|Edge].
- exists 0;rewrite(proj1 WORD_ADD_0 k);split;[exact Ik|split;[reflexivity|split;[pose proof(trie_minimum_block(kinds k));lia|now left]]].
- destruct(kinds k)eqn:K;try contradiction.
+ exists 48;subst a;split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[trie_block_bytes];lia|right;left;auto]]].
+ destruct Edge as(i & Ii & ->);exists(32+i*8);split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[trie_block_bytes];lia|right;right;split;[reflexivity|lia]]]].
Qed.
(* Cache invalidation: +8/+16/+24 of a live node become 0. *)
Theorem witness_memory_invalidate h hp kinds live n(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->holds(witness_memory h hp kinds live)m ->
(forall a,m' a=if decide(List.In a[(n+n2w 8)%w;(n+n2w 16)%w;(n+n2w 24)%w]) then panSem.Word(n2w 0) else m a) ->
holds(witness_memory h hp kinds live)m'.
Proof.
intros Blocks In((G & V & C & E & B) & A) Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[8;16;24] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide _)as[I|_];[|contradiction].
destruct I as[<-|[<-|[<-|[]]]];[exists 8|exists 16|exists 24];(split;[cbn;tauto|reflexivity]). }
assert(Os:forall o,List.In o[8;16;24] ->o+8<=trie_block_bytes(kinds n))
by(intros o Io;pose proof(trie_minimum_block(kinds n));destruct Io as[<-|[<-|[<-|[]]]];lia).
pose proof(node_field_keep hp n live kinds[8;16;24]m m' Blocks In Os W)as Field.
assert(Kf:forall k o,live k ->o+8<=trie_block_bytes(kinds k) ->(o=0 \/32<=o) ->m'(k+n2w o)%w=m(k+n2w o)%w).
{ intros k o Ik Fit O;apply Field;[exact Ik|exact Fit|right;intros[<-|[<-|[<-|[]]]];lia]. }
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- apply(holds_local _ m m');[|exact G].
intros a Cell;destruct(structural_offset kinds live a Cell)as(k & o & Ik & -> & Fit & O).
apply Kf;[exact Ik|exact Fit|destruct O as[->|[(_ & ->)|(_ & O)]];lia].
- apply(holds_local _ m m');[|exact V].
intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(k & off & Ik & -> & Fit & O).
apply Kf;[exact Ik|exact Fit|destruct O as[(_ & O)|(_ & O)];lia].
- intros k Ik;destruct(C k Ik)as(Al & D & Len);split;[exact Al|split;[exact D|]].
destruct(decide(k=n))as[->|Ne].
+ rewrite Mem;destruct(decide _)as[_|No];[cbn[theWord];change(w2n(n2w 0:word 64))with 0;lia|].
exfalso;apply No;right;left;reflexivity.
+ rewrite Field;[exact Len|exact Ik|pose proof(trie_minimum_block(kinds k));lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+ rewrite Kf;[exact Ek|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|lia].
+ intros i I;unfold slot_at,slot_address;rewrite Kf;[exact(Ek i I)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|lia].
- intros k off Ik Key;pose proof(value_field_room _ _ Key)as R.
assert(O:48<=off)by(destruct(kinds k);cbn in Key;try discriminate;injection Key as <-;lia).
rewrite !Kf by(first[exact Ik|lia]);exact(A k off Ik Key).
Qed.
(* Payload replacement of a live leaf by a setter value. *)
Theorem witness_memory_leaf_payload h hp kinds live n ptr len(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->kinds n=leaf_block ->holds(witness_memory h hp kinds live)m ->
setter_value hp h kinds live ptr len ->
(forall a,m' a=if decide(a=(n+n2w 56)%w) then panSem.Word len else if decide(a=(n+n2w 48)%w) then panSem.Word ptr else m a) ->
holds(witness_memory h hp kinds live)m'.
Proof.
intros Blocks In Kn((G & V & C & E & B) & A)(Rg & Apart) Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[48;56] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide(a=(n+n2w 56)%w))as[->|_];[exists 56;split;[cbn;tauto|reflexivity]|].
destruct(decide(a=(n+n2w 48)%w))as[->|_];[exists 48;split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[48;56] ->o+8<=trie_block_bytes(kinds n))
by(intros o Io;rewrite Kn;cbn[trie_block_bytes];destruct Io as[<-|[<-|[]]];lia).
pose proof(node_field_keep hp n live kinds[48;56]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn in NF;pose proof(w2n_lt hp)as HpL.
assert(N48:m'(n+n2w 48)%w=panSem.Word ptr).
{ rewrite Mem;destruct(decide _)as[E56|_];[apply(f_equal w2n)in E56;rewrite !frame_slot_offset in E56 by lia;lia|].
destruct(decide _)as[_|No];[reflexivity|contradiction]. }
assert(N56:m'(n+n2w(48+8))%w=panSem.Word len)by(rewrite Mem;destruct(decide _)as[_|No];[reflexivity|exfalso;apply No;reflexivity]).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- apply(holds_local _ m m');[|exact G].
intros a Cell;destruct(structural_offset kinds live a Cell)as(k & o & Ik & -> & Fit & O).
apply Field;[exact Ik|exact Fit|].
destruct(decide(k=n))as[->|Ne];[right|now left].
destruct O as[->|[(K & _)|(K & _)]];[cbn;lia|rewrite Kn in K;discriminate K|rewrite Kn in K;discriminate K].
- intros k off Ik Key;destruct(V k off Ik Key)as(D1 & D2 & Old);split;[exact D1|split;[exact D2|]].
destruct(decide(k=n))as[->|Ne].
+ rewrite Kn in Key;cbn in Key;injection Key as <-;rewrite N48,N56;exact Rg.
+ pose proof(value_field_room _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact Old.
- intros k Ik;destruct(C k Ik)as(Al & D & Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(trie_minimum_block(kinds k));lia|].
destruct(decide(k=n))as[->|Ne];[right;cbn;lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
intros i I;unfold slot_at,slot_address;rewrite Field;[exact(Ek i I)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
- intros k off Ik Key;destruct(decide(k=n))as[->|Ne].
+ rewrite Kn in Key;cbn in Key;injection Key as <-;rewrite N48,N56;cbn[theWord];exact Apart.
+ pose proof(value_field_room _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact(A k off Ik Key).
Qed.
(* The witness setter predicate with its witnesses named. *)
Definition witness_setter_at {F}(s:state 64 F) h ptr len hp out sec live kinds:=
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\(forall n,live n ->key_workspace_end out<=w2n n) /\
(forall n,live n ->w2n n+trie_block_bytes(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
trie_blocks(w2n hp)live kinds /\(forall n,live n ->w2n sponge_frontier+16<=w2n n) /\
holds(witness_memory h hp kinds live)(memory s) /\memory s(h+n2w 8)%w=panSem.Word sec /\setter_value hp h kinds live ptr len.


Lemma witness_setter_at_transfer {F}(s t:state 64 F) h ptr len hp out sec live kinds:
witness_setter_at s h ptr len hp out sec live kinds ->globals t=globals s ->
holds(witness_memory h hp kinds live)(memory t) ->memory t(h+n2w 8)%w=memory s(h+n2w 8)%w ->
witness_setter_at t h ptr len hp out sec live kinds.
Proof.
intros(P & O & R & K & Kn & Ap & B & Fl & _ & Sec & V) G Mem H8.
unfold witness_setter_at,heap_ptr_at in *;rewrite G,H8.
exact(conj P(conj O(conj R(conj K(conj Kn(conj Ap(conj B(conj Fl(conj Mem(conj Sec V)))))))))).
Qed.
(* The handle's second word is not a word of a live node. *)
Lemma handle_word_apart(h hp n:word 64) kinds live o:
trie_blocks(w2n hp)live kinds ->live n ->(w2n n+trie_block_bytes(kinds n)<=w2n h \/w2n h+16<=w2n n) ->
w2n h+16<=w2n hp ->o+8<=trie_block_bytes(kinds n) ->(h+n2w 8)%w<>(n+n2w o)%w.
Proof.
intros Blocks In Ap Room Fit E;pose proof(proj1 Blocks n In);pose proof(w2n_lt hp).
apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia.
Qed.
(* node_invalidate on a live node keeps the witness setter predicate with the same witnesses. *)
Theorem witness_setter_invalidate {F}(s t:state 64 F) h ptr len hp out sec live kinds n:
code s=guest_table ->witness_setter_at s h ptr len hp out sec live kinds ->live n ->has_word s(strlit "node")n ->
evaluate(invalidate_site,s)=(None,t) ->witness_setter_at t h ptr len hp out sec live kinds.
Proof.
intros C St In N Run;pose proof St as(_ & _ & Room & _ & _ & Ap & Blocks & _ & Mem & _).
destruct(invalidate_call_words s t n C N Run)as(G & W).
apply(witness_setter_at_transfer s t h ptr len hp out sec live kinds St G).
- exact(witness_memory_invalidate h hp kinds live n(memory s)(memory t)Blocks In Mem W).
- rewrite W;destruct(decide _)as[I|_];[exfalso|reflexivity].
pose proof(trie_minimum_block(kinds n)).
destruct I as[E|[E|[E|[]]]];
[refine(handle_word_apart h hp n kinds live 8 Blocks In(Ap n In)Room _(eq_sym E))|
refine(handle_word_apart h hp n kinds live 16 Blocks In(Ap n In)Room _(eq_sym E))|
refine(handle_word_apart h hp n kinds live 24 Blocks In(Ap n In)Room _(eq_sym E))];lia.
Qed.
(* The matched-key leaf update: the setter value replaces the leaf payload, and the leaf is the returned root. *)
Theorem witness_setter_matched_leaf {F}(s t:state 64 F) h ptr len hp out sec live kinds n ret:
witness_setter_at s h ptr len hp out sec live kinds ->live n ->kinds n=leaf_block ->
has_word s(strlit "node")n ->has_word s(strlit "vptr")ptr ->has_word s(strlit "vlen")len ->
evaluate(replace_leaf_payload,s)=(Some(panSem.Return ret),t) ->
ret=ValWord n /\witness_setter_at t h ptr len hp out sec live kinds /\witness_returned_root t h n.
Proof.
intros St In K N P L E;pose proof St as(Ptr & Hash & Room & Low & Above & Ap & Blocks & Fl & Mem & Sec & V).
unfold replace_leaf_payload in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q s t ret eq_refl E) as(u & W1 & Rest) end.
lazymatch type of Rest with evaluate(Seq ?p ?q,_)=_=>destruct(returning_sequence p q u t ret eq_refl Rest) as(v & W2 & End) end.
destruct(header_store s u (strlit "node") n 48 (Var Local(strlit "vptr")) ptr N P W1) as(Loc1 & G1 & S1).
assert(Nu:has_word u(strlit "node")n) by(unfold has_word;rewrite Loc1;exact N).
assert(Lu:has_word u(strlit "vlen")len) by(unfold has_word;rewrite Loc1;exact L).
destruct(header_store u v (strlit "node") n 56 (Var Local(strlit "vlen")) len Nu Lu W2) as(Loc2 & G2 & S2).
assert(Nv:has_word v(strlit "node")n) by(unfold has_word;rewrite Loc2;exact Nu).
destruct(encoding_return v _ (Var Local(strlit "node"))n ret Nv End) as(-> & ->).
assert(Mv:holds(witness_memory h hp kinds live)(memory v)).
{ apply(witness_memory_leaf_payload h hp kinds live n ptr len(memory s)(memory v)Blocks In K Mem V).
intros a;rewrite S2,S1;reflexivity. }
assert(H8:memory v(h+n2w 8)%w=memory s(h+n2w 8)%w).
{ pose proof(proj1 Blocks n In)as NF;rewrite K in NF;cbn[trie_block_bytes]in NF.
rewrite S2,S1;destruct(decide _)as[E56|_];[exfalso;exact(handle_word_apart h hp n kinds live 56 Blocks In(Ap n In)Room ltac:(rewrite K;cbn[trie_block_bytes];lia)E56)|].
destruct(decide _)as[E48|_];[exfalso;exact(handle_word_apart h hp n kinds live 48 Blocks In(Ap n In)Room ltac:(rewrite K;cbn[trie_block_bytes];lia)E48)|reflexivity]. }
assert(Sv:witness_setter_at v h ptr len hp out sec live kinds)
by exact(witness_setter_at_transfer s v h ptr len hp out sec live kinds St(eq_trans G2 G1)Mv H8).
split;[reflexivity|split;[exact Sv|]].
pose proof Sv as(Ptr' & Hash' & _ & _ & _ & _ & _ & _ & Mem' & Sec' & _).
exists hp,out,sec,live,kinds;exact(conj Ptr'(conj Hash'(conj Room(conj Low(conj Above(conj Ap(conj Blocks(conj Fl(conj Mem'(conj Sec'(or_intror In))))))))))).
Qed.
End Qz1264.

Module Qz1265.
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

Import Qz49 Qz2a0.
Import Qz8d5 Qz1249 Qz124a Qz1037 Qz1258 Qzb55 Qzb59 Qz8d4 Qz626 Qz625 Qz3c5 Qz4b Qz40c Qz427 Qzbae Qz162 Qz3ac.
Import Qz1264 Qzb33.
(* Witness split rows, heap level: setter values survive pool growth, live payloads are setter values, and a
   fresh branch's payload and slot stores keep witness_memory. *)
Lemma setter_value_grow(hp hp' h:word 64) kinds ks live more p l:
setter_value hp h kinds live p l ->w2n hp<=w2n hp' ->(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
setter_value hp' h ks more p l.
Proof.
intros((Ln & Rg) & Ap) G Fresh Same;split;[split;[exact Ln|]|exact Ap].
intros Pos;destruct(Rg Pos)as(D & Sp & En & Dj);split;[exact D|split;[exact Sp|split;[lia|]]].
intros n Mn;destruct(Fresh n Mn)as[In|Up];[rewrite(Same n In);exact(Dj n In)|left;lia].
Qed.
Lemma pool_value_setter h hp kinds live m n off:
holds(witness_memory h hp kinds live)m ->live n ->trie_value_offset(kinds n)=Some off ->
setter_value hp h kinds live(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w)).
Proof.
intros((_ & V & _) & A) In Key;destruct(V n off In Key)as(_ & _ & Rg);split;[exact Rg|exact(A n off In Key)].
Qed.
Lemma structural_offset_exact kinds live a:structural_cell kinds live a ->
exists k o,live k /\a=(k+n2w o)%w /\o+8<=trie_block_bytes(kinds k) /\
(o=0 \/(kinds k=extension_block /\o=48) \/(kinds k=branch_block /\exists i,i<16 /\o=32+i*8)).
Proof.
intros(k & Ik & Edge);exists k.
destruct Edge as[->|Edge].
- exists 0;rewrite(proj1 WORD_ADD_0 k);split;[exact Ik|split;[reflexivity|split;[pose proof(trie_minimum_block(kinds k));lia|now left]]].
- destruct(kinds k)eqn:K;try contradiction.
+ exists 48;subst a;split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[trie_block_bytes];lia|right;left;auto]]].
+ destruct Edge as(i & Ii & ->);exists(32+i*8);split;[exact Ik|split;[reflexivity|split;[try rewrite K;cbn[trie_block_bytes];lia|right;right;split;[reflexivity|exists i;auto]]]].
Qed.
(* Terminal payload of a live branch: +160/+168 take a setter value. *)
Theorem witness_memory_branch_payload h hp kinds live n ptr len(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->kinds n=branch_block ->holds(witness_memory h hp kinds live)m ->
setter_value hp h kinds live ptr len ->
(forall a,m' a=if decide(a=(n+n2w 168)%w) then panSem.Word len else if decide(a=(n+n2w 160)%w) then panSem.Word ptr else m a) ->
holds(witness_memory h hp kinds live)m'.
Proof.
intros Blocks In Kn((G & V & C & E & B) & A)(Rg & Apart) Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[160;168] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide(a=(n+n2w 168)%w))as[->|_];[exists 168;split;[cbn;tauto|reflexivity]|].
destruct(decide(a=(n+n2w 160)%w))as[->|_];[exists 160;split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[160;168] ->o+8<=trie_block_bytes(kinds n))
by(intros o Io;rewrite Kn;cbn[trie_block_bytes];destruct Io as[<-|[<-|[]]];lia).
pose proof(node_field_keep hp n live kinds[160;168]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp)as HpL.
assert(N160:m'(n+n2w 160)%w=panSem.Word ptr).
{ rewrite Mem;destruct(decide _)as[E1|_];[apply(f_equal w2n)in E1;rewrite !frame_slot_offset in E1 by lia;lia|].
destruct(decide _)as[_|No];[reflexivity|contradiction]. }
assert(N168:m'(n+n2w(160+8))%w=panSem.Word len)by(rewrite Mem;destruct(decide _)as[_|No];[reflexivity|exfalso;apply No;reflexivity]).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- apply(holds_local _ m m');[|exact G].
intros a Cell;destruct(structural_offset_exact kinds live a Cell)as(k & o & Ik & -> & Fit & O).
apply Field;[exact Ik|exact Fit|].
destruct(decide(k=n))as[->|Ne];[right|now left].
destruct O as[->|[(K & _)|(K & i & Ii & ->)]];[cbn;lia|rewrite Kn in K;discriminate K|intros[E1|[E1|[]]];lia].
- intros k off Ik Key;destruct(V k off Ik Key)as(D1 & D2 & Old);split;[exact D1|split;[exact D2|]].
destruct(decide(k=n))as[->|Ne].
+ rewrite Kn in Key;cbn in Key;injection Key as <-;rewrite N160,N168;exact Rg.
+ pose proof(value_field_room _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact Old.
- intros k Ik;destruct(C k Ik)as(Al & D & Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(trie_minimum_block(kinds k));lia|].
destruct(decide(k=n))as[->|Ne];[right;intros[E1|[E1|[]]];lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
+ intros i I;unfold slot_at,slot_address;rewrite Field;[exact(Ek i I)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|].
destruct(decide(k=n))as[->|Ne];[right;intros[E1|[E1|[]]];lia|now left].
- intros k off Ik Key;destruct(decide(k=n))as[->|Ne].
+ rewrite Kn in Key;cbn in Key;injection Key as <-;rewrite N160,N168;cbn[theWord];exact Apart.
+ pose proof(value_field_room _ _ Key);rewrite !Field by(first[exact Ik|lia|now left]);exact(A k off Ik Key).
Qed.
(* Slot store of a live branch: slot i takes a live child other than the branch. *)
Theorem witness_memory_branch_slot h hp kinds live n i c(m m':word_heap):
trie_blocks(w2n hp)live kinds ->live n ->kinds n=branch_block ->i<16 ->live_child live c ->c<>n ->
holds(witness_memory h hp kinds live)m ->
(forall a,m' a=if decide(a=slot_address n i) then panSem.Word c else m a) ->
holds(witness_memory h hp kinds live)m'.
Proof.
intros Blocks In Kn I Child Ne((G & V & C & E & B) & A) Mem.
assert(W:forall a,m' a<>m a ->exists o,List.In o[32+i*8] /\a=(n+n2w o)%w).
{ intros a Ch;rewrite Mem in Ch;destruct(decide _)as[->|_];[exists(32+i*8);split;[cbn;tauto|reflexivity]|contradiction]. }
assert(Os:forall o,List.In o[32+i*8] ->o+8<=trie_block_bytes(kinds n))
by(intros o Io;rewrite Kn;cbn[trie_block_bytes];destruct Io as[<-|[]];lia).
pose proof(node_field_keep hp n live kinds[32+i*8]m m' Blocks In Os W)as Field.
pose proof(proj1 Blocks n In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp)as HpL.
assert(Out:forall o,o<>32+i*8 ->~List.In o[32+i*8])by(intros o O[E'|[]];lia).
split;[split;[|split;[|split;[|split;[|exact B]]]]|].
- intros k Ik;destruct(G k Ik)as(Tag & Ed).
assert(T0:m' k=m k).
{ pose proof(Field k 0 Ik ltac:(pose proof(trie_minimum_block(kinds k));lia))as X.
rewrite(proj1 WORD_ADD_0 k)in X;apply X;destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left]. }
rewrite T0;split;[exact Tag|].
destruct(kinds k)eqn:K;cbn[stored_edges]in Ed|-*;try exact Ed.
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ed|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
+ intros j J;destruct(decide(k=n))as[->|Nk].
* destruct(decide(j=i))as[->|Nj].
-- unfold slot_at;rewrite Mem;destruct(decide _)as[_|No];[cbn[theWord];exact Child|exfalso;apply No;reflexivity].
-- unfold slot_at,slot_address;rewrite Field;[exact(Ed j J)|exact In|rewrite Kn;cbn[trie_block_bytes];lia|right;apply Out;lia].
* unfold slot_at,slot_address;rewrite Field;[exact(Ed j J)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
- apply(holds_local _ m m');[|exact V].
intros a Cell;destruct(trie_value_cell_offset _ _ _ Cell)as(k & off & Ik & -> & Fit & O).
apply Field;[exact Ik|exact Fit|destruct(decide(k=n))as[->|Nk];[right;apply Out;destruct O as[(K & _)|(_ & O)];[rewrite Kn in K;discriminate K|lia]|now left]].
- intros k Ik;destruct(C k Ik)as(Al & D & Len);split;[exact Al|split;[exact D|]].
rewrite Field;[exact Len|exact Ik|pose proof(trie_minimum_block(kinds k));lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;lia|now left].
- intros k Ik;pose proof(E k Ik)as Ek;destruct(kinds k)eqn:K;try exact Ek.
+ assert(k<>n)by(intros ->;rewrite Kn in K;discriminate K).
rewrite Field;[exact Ek|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
+ intros j J;destruct(decide(k=n))as[->|Nk].
* destruct(decide(j=i))as[->|Nj].
-- unfold slot_at;rewrite Mem;destruct(decide _)as[_|No];[cbn[theWord];exact Ne|exfalso;apply No;reflexivity].
-- unfold slot_at,slot_address;rewrite Field;[exact(Ek j J)|exact In|rewrite Kn;cbn[trie_block_bytes];lia|right;apply Out;lia].
* unfold slot_at,slot_address;rewrite Field;[exact(Ek j J)|exact Ik|try rewrite K;cbn[trie_block_bytes];lia|now left].
- intros k off Ik Key;pose proof(value_field_room _ _ Key)as R.
assert(Ok:forall o,o=off \/o=off+8 ->m'(k+n2w o)%w=m(k+n2w o)%w).
{ intros o Oo;apply Field;[exact Ik|destruct Oo as[->| ->];lia|].
destruct(decide(k=n))as[->|Nk];[right;apply Out;rewrite Kn in Key;cbn in Key;injection Key as <-;lia|now left]. }
rewrite(Ok off(or_introl eq_refl)),(Ok(off+8)(or_intror eq_refl));exact(A k off Ik Key).
Qed.
End Qz1265.

Module Qz1266.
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
Import Qz1b Qz3e Qz3a3 Qz159 Qz3c Qz359 Qz17 Qz37e Qz880 Qz881 Qz882 Qz883 Qz62b Qz7f.
Import lemmas.
Import Qz884 Qzba Qz37d Qz30c Qz96 Qz465 Qz62c Qz888 Qz88c Qz7a.
Import Parameters.
Import Qz88d Qz320 Qz46b Qz34f Qz31c Qzba Qz31f.
Import Qz886 Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz436 Qz400 Qz39b Qz3fc Qz3fa Qz89c Qz89d Qz40c Qz46 Qz40a Qz89e Qz891.
Import Qz8a1 Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz8a5 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz86b Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.

Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz196 Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz886.
Import Qz8c0 Qz89d Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.

Import Qz8cf Qz8d0 Qz89b Qz899 Qz898 Qz63.
Import Qz8db.
Import Qz2a5 Qz8a1.

Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz8ca.

Import Qz8cb Qz4ca Qz49 Qz2a0 Qz191 Qz8ce Qz313 Qz8c Qz1a2.
Import Qz8d1.
Import Qz8d6 Qz8d7 Qz8d2 Qz8d5 Qz8d4.
Import alist.
Import finite_map.
Import option.
Import alignment.
Import Parameters SourceSemantics.
Import panSem.
Import asm.

Import Base.
Import Qz8d7 Qz8ce Qz1037 Qz1035 Qz427 Qz40c Qzb55 Qzb33 Qzb59 Qz8d5 Qz89f Qz3fc Qz162 Qz39b.
Import Qz1249 Qz874 Qz319 Qz1ad Qz1248 Qz328 Qz63 Qzc36 Qz1c8.
Import alignment.
Import Parameters SourceSemantics.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import alignment.
Import Qz124a Qz1249 Qz1264 Qz1265 Qz63 Qz1248 Qzb33 Qz8d4 Qzc36 Qz874 Qza8 Qz87a Qz899 Qzb55 Qz1037 Qz427 Qz40c Qz162 Qz1258 Qzb59 Qzbae.
(* The witness setter pool without the pending setter value. *)
Definition witness_pool_at {F}(s:state 64 F) h hp out sec live kinds:=
heap_ptr_at s hp /\FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n h+16<=w2n hp /\
key_workspace_end out<=w2n h /\(forall n,live n ->key_workspace_end out<=w2n n) /\
(forall n,live n ->w2n n+trie_block_bytes(kinds n)<=w2n h \/w2n h+16<=w2n n) /\
trie_blocks(w2n hp)live kinds /\(forall n,live n ->w2n sponge_frontier+16<=w2n n) /\
holds(witness_memory h hp kinds live)(memory s) /\memory s(h+n2w 8)%w=panSem.Word sec.
Lemma witness_setter_at_pool {F}(s:state 64 F) h ptr len hp out sec live kinds:
witness_setter_at s h ptr len hp out sec live kinds <->witness_pool_at s h hp out sec live kinds /\setter_value hp h kinds live ptr len.
Proof.
split.
- intros(A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11);exact(conj(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9 A10))))))))) A11).
- intros((A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10) & A11);exact(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7(conj A8(conj A9(conj A10 A11)))))))))).
Qed.
(* A freshly allocated node with a well-formed block joins the witness pool. *)
Theorem witness_pool_fresh {F}(s t:state 64 F) h hp out sec live kinds size value k:
witness_pool_at s h hp out sec live kinds ->fresh_node s t hp size value ->
trie_block_bytes k<=size ->sourceBase<=w2n hp ->aligned 3 hp ->
memory t hp=panSem.Word(trie_block_tag k) ->stored_edges(fun x=>live x \/x=hp)k(memory t)hp ->
w2n(theWord(memory t(hp+n2w 16)%w))<=heapEnd ->
match k with extension_block=>theWord(memory t(hp+n2w 48)%w)<>hp|branch_block=>forall i,i<16 ->slot_at(memory t)hp i<>hp|_=>True end ->
(forall off,trie_value_offset k=Some off ->setter_value hp h kinds live(theWord(memory t(hp+n2w off)%w))(theWord(memory t(hp+n2w(off+8))%w))) ->
witness_pool_at t h(heap_next hp(n2w size))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp k).
Proof.
intros(Ptr & Hash & Room & Low & Above & Ap & Blocks & Fl & Mem & Sec)(-> & Size & Limit & G & Outside) Kb HBase HAl Tag Ed Cache Edge Val.
set(next:=heap_next hp(n2w size))in *;set(more:=fun x=>live x \/x=hp);set(ks:=extended_kind kinds hp k).
pose proof Mem as((Graph & Values & Caches & Edges & Bnd) & HApart).
pose proof(w2n_lt hp)as HpL;pose proof(w2n_lt next)as NL.
change(w2n heap_limit)with 2952790016 in Limit.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Outside;left;lia).
assert(Field:forall n o,live n ->o+8<=trie_block_bytes(kinds n) ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Fit;pose proof(Bnd n In);apply Old;rewrite frame_slot_offset by lia;lia. }
assert(Fresh:~live hp)by(intro I;pose proof(Bnd hp I);pose proof(trie_minimum_block(kinds hp));lia).
assert(KOld:forall n,live n ->ks n=kinds n)
by(intros n In;unfold ks,extended_kind;destruct(decide(n=hp))as[->|_];[contradiction|reflexivity]).
assert(KNew:ks hp=k)by(unfold ks,extended_kind;destruct(decide _);congruence).
assert(Grow:forall n,more n ->live n \/w2n hp<=w2n n)by(intros n[In| ->];[now left|right;lia]).
assert(OldValue:forall n off,live n ->trie_value_offset(kinds n)=Some off ->
setter_value next h ks more(theWord(memory t(n+n2w off)%w))(theWord(memory t(n+n2w(off+8))%w))).
{ intros n off In Key;pose proof(value_field_room _ _ Key)as R.
rewrite !Field by(first[exact In|lia]).
exact(setter_value_grow hp next h kinds ks live more _ _(pool_value_setter h hp kinds live(memory s)n off Mem In Key)ltac:(lia)Grow KOld). }
assert(NewValue:forall off,trie_value_offset k=Some off ->
setter_value next h ks more(theWord(memory t(hp+n2w off)%w))(theWord(memory t(hp+n2w(off+8))%w))).
{ intros off Key;exact(setter_value_grow hp next h kinds ks live more _ _(Val off Key)ltac:(lia)Grow KOld). }
unfold witness_pool_at,heap_ptr_at;rewrite G,!FLOOKUP_UPDATE.
split;[reflexivity|split;[exact Hash|split;[lia|split;[exact Low|]]]].
split;[intros n[In| ->];[exact(Above n In)|lia]|].
split;[intros n[In| ->];[rewrite KOld by exact In;exact(Ap n In)|right;lia]|].
split;[exact(allocate_trie_block live kinds hp(w2n next)k Blocks ltac:(lia))|].
split;[intros n[In| ->];[exact(Fl n In)|unfold key_workspace_end in Low;pose proof(N.le_max_l(w2n sponge_frontier)(w2n out+40));lia]|].
split;[|rewrite Outside;[exact Sec|left;rewrite frame_slot_offset by lia;lia]].
split;[split;[|split;[|split;[|split]]]|].
- intros n[In| ->].
+ rewrite KOld by exact In;destruct(Graph n In)as(Tg & Eo).
assert(T0:memory t n=memory s n)by(pose proof(Field n 0 In ltac:(pose proof(trie_minimum_block(kinds n));lia))as X;rewrite(proj1 WORD_ADD_0 n)in X;exact X).
rewrite T0;split;[exact Tg|].
destruct(kinds n)eqn:K;cbn[stored_edges]in Eo|-*;try exact Logic.I.
* rewrite Field;[|exact In|rewrite K;cbn[trie_block_bytes];lia].
destruct Eo as[Z|I];[now left|right;left;exact I].
* intros i I;unfold slot_at,slot_address;rewrite Field;[|exact In|rewrite K;cbn[trie_block_bytes];lia].
destruct(Eo i I)as[Z|J];[now left|right;left;exact J].
+ rewrite KNew,Tag;cbn[theWord];split;[reflexivity|exact Ed].
- intros n off[In| ->]Key.
+ rewrite KOld in Key by exact In;destruct(Values n off In Key)as(D1 & D2 & _).
pose proof(value_field_room _ _ Key)as R.
split;[exact D1|split;[exact D2|exact(proj1(OldValue n off In Key))]].
+ rewrite KNew in Key;pose proof(value_field_room _ _ Key)as R.
assert(O8:off mod 8=0)by(destruct k;cbn in Key;try discriminate;injection Key as <-;reflexivity).
split;[apply fresh_word_domain;[exact HBase|exact O8|change scratchStart with 2952790016;lia|exact HAl]|].
split;[apply fresh_word_domain;[exact HBase|rewrite N.add_mod by discriminate;rewrite O8;reflexivity|change scratchStart with 2952790016;lia|exact HAl]|].
exact(proj1(NewValue off Key)).
- intros n[In| ->].
+ destruct(Caches n In)as(Al & Dm & Ln);split;[exact Al|split;[exact Dm|rewrite Field by(first[exact In|pose proof(trie_minimum_block(kinds n));lia]);exact Ln]].
+ split;[exact HAl|split;[apply fresh_cache_domain;[exact HBase|change scratchStart with 2952790016;pose proof(trie_minimum_block k);lia|exact HAl]|exact Cache]].
- intros n[In| ->].
+ pose proof(Edges n In)as En;rewrite KOld by exact In;destruct(kinds n)eqn:K;try exact En.
* rewrite Field by(first[exact In|rewrite K;cbn[trie_block_bytes];lia]);exact En.
* intros i I;unfold slot_at,slot_address;rewrite Field by(first[exact In|rewrite K;cbn[trie_block_bytes];lia]);exact(En i I).
+ rewrite KNew;exact Edge.
- intros n[In| ->];[rewrite KOld by exact In;pose proof(Bnd n In);lia|rewrite KNew;lia].
- intros n off[In| ->]Key.
+ rewrite KOld in Key by exact In;exact(proj2(OldValue n off In Key)).
+ rewrite KNew in Key;exact(proj2(NewValue off Key)).
Qed.
(* node_new_leaf with any setter value (the old leaf's payload or the inserted value). *)
Theorem witness_pool_new_leaf {F}(start s t:state 64 F) h hp out sec live kinds nib nlen vp vl ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_node_new_leaf)s ->
witness_pool_at s h hp out sec live kinds ->setter_value hp h kinds live vp vl ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\globals t=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 64))) /\
(forall a,w2n a<w2n hp ->memory t a=memory s a) /\
witness_pool_at t h(heap_next hp(n2w 64))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block).
Proof.
intros M B At Pool V Ni Nl Vp Vn E;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_leaf) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"vptr";"vlen"])s) by(intros k [<-|[<-|[<-|[<-|[]]]]];eexists;eassumption).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(leaf_fresh s t hp ret C Ptr HLim Sc E) as Fresh.
destruct(allocated_trie_leaf_values s t hp nib nlen vp vl ret C Ptr Ni Nl Vp Vn E)as(Tag & P48 & L56).
assert(Ms:mapped s)by(split;[exact C|rewrite(reached_domain _ _ _ _ At);exact(proj2 M)]).
destruct(allocated_leaf_cache s t hp nib nlen vp vl ret Ms Ptr HLim Ni Nl Vp Vn E)as(C16 & _).
pose proof Fresh as(Ret & _ & _ & G & Outside).
split;[exact Ret|split;[exact G|split;[intros a A;apply Outside;left;exact A|]]].
apply(witness_pool_fresh s t h hp out sec live kinds 64 ret leaf_block Pool Fresh);
[cbn;lia|exact HBase|exact HAl|exact Tag|exact Logic.I|rewrite C16;cbn;lia|exact Logic.I|].
intros off Key;cbn in Key;injection Key as <-;change(48+8)with 56;rewrite P48,L56;cbn[theWord];exact V.
Qed.
(* node_new_branch: empty slots, empty payload, null cache. *)
Theorem witness_pool_new_branch {F}(start s t:state 64 F) h hp out sec live kinds ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_node_new_branch)s ->
witness_pool_at s h hp out sec live kinds ->
evaluate(function_body guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\globals t=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 176))) /\
(forall a,w2n a<w2n hp ->memory t a=memory s a) /\(forall i,i<16 ->slot_at(memory t)hp i=n2w 0) /\
witness_pool_at t h(heap_next hp(n2w 176))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp branch_block).
Proof.
intros M B At Pool E;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_branch) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(branch_fresh s t hp ret C Ptr HLim HAl E) as Fresh.
destruct(new_branch_fields s t hp ret C Ptr HLim HAl E)as(Tag & Zero).
pose proof Fresh as(Ret & _ & _ & G & Outside).
assert(Slots:forall i,i<16 ->slot_at(memory t)hp i=n2w 0).
{ intros i I;unfold slot_at,slot_address;replace(32+i*8)with(8*(4+i))by lia;rewrite Zero by lia;reflexivity. }
assert(Nz:hp<>n2w 0)by(intro Z;rewrite Z in HBase;change(w2n(n2w 0:word 64))with 0 in HBase;change sourceBase with 2701131776 in HBase;lia).
split;[exact Ret|split;[exact G|split;[intros a A;apply Outside;left;exact A|split;[exact Slots|]]]].
apply(witness_pool_fresh s t h hp out sec live kinds 176 ret branch_block Pool Fresh);
[cbn;lia|exact HBase|exact HAl|exact Tag| |replace 16 with(8*2)by lia;rewrite Zero by lia;cbn;lia| |].
- intros i I;rewrite Slots by exact I;now left.
- intros i I;rewrite Slots by exact I;intro E1;exact(Nz(eq_sym E1)).
- intros off Key;cbn in Key;injection Key as <-.
replace 160 with(8*20)by lia;replace(8*20+8)with(8*21)by lia;rewrite !Zero by lia;cbn[theWord].
split;[split;[cbn;lia|intro P;discriminate P]|intro P;discriminate P].
Qed.
End Qz1266.

Module Qz1267.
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
Import Qz916 Qz90e Qz910 Qz911 Qz917 Qz90d.
Import Qz909 Qz895 Qz906 Qz908 Qz90a Qz90c Qz920.
Import Qz921 Qz8dc Qza8.
Import Qz925 Qz926 Qz8f5 Qz877 Qz878 Qz876 Qz875.
Import Qz927 Qz903 Qz6bc Qz4ef.
Import Qz928 Qz778 Qz2a0 Qz87b.
Import alignment.
Import Qz124a Qz1249 Qz1264 Qz1265 Qz1266 Qz1037 Qzb33 Qz427 Qz40c Qz162 Qzb55 Qz1258 Qz1b.
Lemma witness_pool_transfer {F}(s t:state 64 F) h hp out sec live kinds:
witness_pool_at s h hp out sec live kinds ->globals t=globals s ->
holds(witness_memory h hp kinds live)(memory t) ->memory t(h+n2w 8)%w=memory s(h+n2w 8)%w ->
witness_pool_at t h hp out sec live kinds.
Proof.
intros(P & O & R & K & Kn & Ap & B & Fl & _ & Sec) G Mem H8.
unfold witness_pool_at,heap_ptr_at in *;rewrite G,H8.
exact(conj P(conj O(conj R(conj K(conj Kn(conj Ap(conj B(conj Fl(conj Mem Sec))))))))).
Qed.
Definition witness_split_input {F}(s:state 64 F)(h kb hp:word 64) live kinds k l v vl:=exists key len vp vn,
has_word s k key /\has_word s l len /\has_word s v vp /\has_word s vl vn /\setter_value hp h kinds live vp vn /\
(len<>n2w 0 ->exists i,i<16 /\w2n(byte_align key)<w2n kb /\eval s(LoadByte(panLang.Const key))=Some(ValWord(n2w i))).
Lemma witness_split_input_transport {F}(s t:state 64 F)(h kb hp hp':word 64) live kinds more ks k l v vl:
witness_split_input s h kb hp live kinds k l v vl ->
(forall name w,List.In name[k;l;v;vl] ->has_word s name w ->has_word t name w) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a<w2n kb ->memory t a=memory s a) ->
w2n hp<=w2n hp' ->(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
witness_split_input t h kb hp' more ks k l v vl.
Proof.
intros(key & len & vp & vn & K & L & Vp & Vn & V & Key) Loc D Be Mem G Grow Same.
exists key,len,vp,vn;split;[apply Loc;[cbn;tauto|exact K]|split;[apply Loc;[cbn;tauto|exact L]|split;[apply Loc;[cbn;tauto|exact Vp]|split;[apply Loc;[cbn;tauto|exact Vn]|]]]].
split;[exact(setter_value_grow hp hp' h kinds ks live more vp vn V G Grow Same)|].
intros Z;destruct(Key Z)as(i & I & Lo & Byte);exists i;split;[exact I|split;[exact Lo|]].
rewrite(keep_split_byte s t key D Be);[exact Byte|apply Mem;exact Lo].
Qed.
(* Terminal step: the branch payload takes the pending setter value. *)
Theorem witness_terminal_store {F}(s t:state 64 F) h hp out sec live kinds node v vl vp vn:
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=branch_block ->setter_value hp h kinds live vp vn ->
has_word s(strlit "br")node ->has_word s v vp ->has_word s vl vn ->
evaluate(terminal_stores(strlit "br")v vl,s)=(None,t) ->
witness_pool_at t h hp out sec live kinds /\locals t=locals s /\memaddrs t=memaddrs s /\be t=be s /\
(forall a,w2n a<w2n node ->memory t a=memory s a).
Proof.
intros Pool In Kn V N Vp Vn Run;pose proof Pool as(_ & _ & Room & _ & _ & Ap & Blocks & _ & Mem & _).
unfold terminal_stores in Run;destruct(seq_done _ _ _ _ Run)as(u & W1 & W2).
destruct(header_store s u (strlit "br") node 160 (Var Local v) vp N Vp W1) as(Lu & Gu & S1).
assert(Nu:has_word u(strlit "br")node) by(unfold has_word;rewrite Lu;exact N).
assert(Vu:has_word u vl vn) by(unfold has_word;rewrite Lu;exact Vn).
destruct(header_store u t (strlit "br") node 168 (Var Local vl) vn Nu Vu W2) as(Lt & Gt & S2).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Be & _).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp).
assert(MemT:forall a,memory t a=if decide(a=(node+n2w 168)%w) then panSem.Word vn else if decide(a=(node+n2w 160)%w) then panSem.Word vp else memory s a)
by(intros a;rewrite S2,S1;reflexivity).
split;[|split;[rewrite Lt,Lu;reflexivity|split;[exact D|split;[exact Be|]]]].
- apply(witness_pool_transfer s t h hp out sec live kinds Pool(eq_trans Gt Gu)).
+ exact(witness_memory_branch_payload h hp kinds live node vp vn(memory s)(memory t)Blocks In Kn Mem V MemT).
+ rewrite MemT;destruct(decide _)as[E|_];[exfalso;exact(handle_word_apart h hp node kinds live 168 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[trie_block_bytes];lia)E)|].
destruct(decide _)as[E|_];[exfalso;exact(handle_word_apart h hp node kinds live 160 Blocks In(Ap node In)Room ltac:(rewrite Kn;cbn[trie_block_bytes];lia)E)|reflexivity].
- intros a A;rewrite MemT;destruct(decide _)as[->|_];[rewrite frame_slot_offset in A by lia;lia|].
destruct(decide _)as[->|_];[rewrite frame_slot_offset in A by lia;lia|reflexivity].
Qed.
(* Attach step: a fresh leaf with the pending setter value goes into the slot selected by the first key nibble. *)
Theorem witness_split_attach {F}(start s t:state 64 F) h hp out sec live kinds node lf k l v vl key len vp vn i:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(split_attach lf k l v vl)s ->
witness_pool_at s h hp out sec live kinds ->live node ->kinds node=branch_block ->setter_value hp h kinds live vp vn ->
has_word s(strlit "br")node ->has_word s k key ->has_word s l len ->has_word s v vp ->has_word s vl vn ->
lf<>strlit "br" ->lf<>k ->w2n(byte_align key)<w2n hp ->i<16 ->
eval s(LoadByte(panLang.Const key))=Some(ValWord(n2w i)) ->
evaluate(split_attach lf k l v vl,s)=(None,t) ->
witness_pool_at t h(heap_next hp(n2w 64))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block) /\
locals t=locals s /\memaddrs t=memaddrs s /\be t=be s /\(forall a,w2n a<w2n node ->memory t a=memory s a).
Proof.
intros M B At Pool In Kn V Br K L Vp Vn FB FK KeyLow I Byte Run.
pose proof(normal_bind_clock _ _ _ _ _ _ _ Run)as Ck.
destruct(evaluate_invariants _ _ _ _ Run)as(DomR & _ & BeR & _).
destruct(normal_bind _ _ _ _ _ _ _ Run) as (vs & b & ls & sh & ret & z & u & Args & Look & Alloc & Write & ->).
assert(Enter:Qz7e.entry_call s(strlit "node_new_leaf")(split_leaf_args k l v vl)b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ _ _ _ _ Enter))as AtLeaf.
assert(D:FLOOKUP guest_table(strlit "node_new_leaf")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],(function_body guestFn_node_new_leaf,One)))by(vm_compute;reflexivity).
cbn [split_leaf_args extra.OPT_MMAP eval] in Args;rewrite K,L,Vp,Vn in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(path_code _ _ (proj1 M) _ _ At),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in * end.
pose proof Pool as(_ & _ & Room & _ & _ & Ap & Blocks & _).
pose proof(proj1 Blocks node In)as NF;rewrite Kn in NF;cbn[trie_block_bytes]in NF;pose proof(w2n_lt hp)as HpL.
assert(Pc:witness_pool_at callee h hp out sec live kinds)by exact Pool.
assert(Hc:has_word callee(strlit "nib")(key+n2w 1)%w /\has_word callee(strlit "nlen")(len-n2w 1)%w /\
has_word callee(strlit "vptr")vp /\has_word callee(strlit "vlen")vn).
{ unfold callee,has_word;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(H1 & H2 & H3 & H4).
destruct(witness_pool_new_leaf start callee z h hp out sec live kinds _ _ vp vn ret M B AtLeaf Pc V H1 H2 H3 H4 Alloc)as(-> & G & Below & Pool').
set(entry:=set_var lf(ValWord hp)(set_locals(locals s)z))in Write.
assert(Nb:has_word entry(strlit "br")node)by(unfold entry;apply bind_other;[congruence|exact Br]).
assert(Kk:has_word entry k key)by(unfold entry;apply bind_other;[congruence|exact K]).
assert(Leaf:has_word entry lf hp)by apply bind_same.
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dz & _ & Bz & _).
assert(KeyByte:eval entry(LoadByte(panLang.Const key))=Some(ValWord(n2w i))).
{ rewrite(keep_split_byte s entry key Dz Bz);[exact Byte|change(memory z(byte_align key)=memory s(byte_align key));apply Below;exact KeyLow]. }
pose proof(split_slot_address entry _ _ node key i Nb Kk KeyByte) as Addr.
destruct(stored_word _ _ _ (Var Local lf) _ _ Addr Leaf Write) as (_ & Cell & Away).
destruct(store_keeps_bindings _ _ _ _ Write) as (Loc & Gl).
set(next:=heap_next hp(n2w 64))in *;set(more:=fun x=>live x \/x=hp);set(ks:=extended_kind kinds hp leaf_block).
assert(KsN:ks node=branch_block).
{ unfold ks,extended_kind;destruct(decide(node=hp))as[->|_];[lia|exact Kn]. }
assert(Sl:w2n(slot_address node i)=w2n node+32+i*8)by(unfold slot_address;rewrite frame_slot_offset by lia;lia).
pose proof Pool' as(_ & _ & Room' & _ & _ & Ap' & Blocks' & _ & Mem' & _).
assert(MemU:holds(witness_memory h next ks more)(memory u)).
{ apply(witness_memory_branch_slot h next ks more node i hp(memory entry)(memory u)Blocks'(or_introl In)KsN I(or_intror(or_intror eq_refl)));
[intro E;subst node;lia|exact Mem'|].
intros a;destruct(decide _)as[->|Ne];[exact Cell|exact(Away a Ne)]. }
assert(PoolU:witness_pool_at u h next out sec more ks).
{ apply(witness_pool_transfer entry u h next out sec more ks Pool' Gl MemU).
apply Away;unfold slot_address;intro E;apply(handle_word_apart h next node ks more(32+i*8)Blocks'(or_introl In)(Ap' node(or_introl In))Room');
[rewrite KsN;cbn[trie_block_bytes];lia|exact E]. }
split;[exact PoolU|split;[|split;[exact DomR|split;[exact BeR|]]]].
- unfold leave_local;cbn [locals set_locals];rewrite Loc;unfold entry;cbn [set_var set_locals locals];apply restore_single.
- intros a A;change(memory u a=memory s a);rewrite Away;[apply Below;lia|intro E;rewrite E,Sl in A;lia].
Qed.
(* One split step: the terminal payload when the remaining key is empty, otherwise an attached leaf. *)


(* _create_branch_from_two_leaves over the witness pool. *)
End Qz1267.

Module Qz1268.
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
Import alignment.
Import Qz36c Qz124a Qz1249 Qz1264 Qz1265 Qz1266 Qz1267 Qz1037 Qzb33 Qz427 Qz40c Qz162 Qzb55 Qz1258 Qz1b Qz63 Qz899 Qz383 Qz8f3 Qz64 Qz35a Qz49 Qz4d Qz3ac Qz8f4 Qz87b Qz630 Qz2ff.
(* node_new_ext writes its whole header, including the null cache. *)
Theorem extension_header_fields {F} (s t:state 64 F) nib len child out:
code s=guest_table ->has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return out),t) ->
exists q,out=ValWord q /\memory t(q+n2w 0)%w=panSem.Word(n2w 2) /\memory t(q+n2w 16)%w=panSem.Word(n2w 0) /\
memory t(q+n2w 32)%w=panSem.Word nib /\memory t(q+n2w 40)%w=panSem.Word len /\memory t(q+n2w 48)%w=panSem.Word child.
Proof.
intros Code Nib Len Child Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & ptr & u & v & [= <-] & L & Init & Fields & ->).
unfold lookup_code in L;rewrite Code,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Init with evaluate(_,?st)=_=>set(callee:=st) in Init end.
destruct(heap_alloc_return callee u (n2w 56) ptr Code ltac:(unfold has_word;change(FLOOKUP (FEMPTY |+ (strlit "n",ValWord(n2w 56:word 64)))(strlit "n")=Some(ValWord(n2w 56)));rewrite FLOOKUP_UPDATE;reflexivity) Init) as (q & _ & _ & _ & -> & _).
set(entry:=set_var(strlit "nd")(ValWord q)(set_locals(locals s)u)) in Fields.
assert(T:store_trace entry q (ValWord q) (extension_node_writes nib len child) (node_tail guestFn_node_new_ext)).
{ apply extension_node_trace;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity. }
destruct(store_trace_sound _ _ _ _ _ _ _ _ eq_refl T Fields) as (Val & _ & Mem).
exists q;split;[exact Val|];cbn [leave_local set_locals memory].
assert(Fit:List.Forall (fun x:N*word 64=>fst x<dimword 64) (extension_node_writes nib len child)) by repeat constructor.
repeat split.
all: rewrite (Mem _),read_written_offset;[reflexivity|reflexivity|exact Fit].
Qed.
(* node_new_ext over the witness pool: a fresh extension to a live child. *)
Theorem witness_pool_new_ext {F}(start s t:state 64 F) h hp out sec live kinds nib len child ret:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_node_new_ext)s ->
witness_pool_at s h hp out sec live kinds ->live_child live child ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
ret=ValWord hp /\globals t=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 56))) /\
(forall a,w2n a<w2n hp ->memory t a=memory s a) /\
witness_pool_at t h(heap_next hp(n2w 56))out sec(fun x=>live x \/x=hp)(extended_kind kinds hp extension_block).
Proof.
intros M B At Pool Ch Ni Nl Nc E;destruct(node_alloc_site_heap start s (function_body guestFn_node_new_ext) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
assert(Sc:scalar_bindings(List.map strlit ["nib";"nlen";"child"])s) by(intros k [<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
pose proof(extension_fresh s t hp ret C Ptr HLim Sc E) as Fresh.
destruct(extension_header_fields s t nib len child ret C Ni Nl Nc E)as(q & Rq & Tag & C16 & _ & _ & L48).
pose proof Fresh as(Ret & _ & _ & G & Outside).
rewrite Ret in Rq;injection Rq as <-.
rewrite(proj1 WORD_ADD_0 hp)in Tag.
assert(Nz:hp<>n2w 0)by(intro Z;rewrite Z in HBase;change(w2n(n2w 0:word 64))with 0 in HBase;change sourceBase with 2701131776 in HBase;lia).
split;[exact Ret|split;[exact G|split;[intros a A;apply Outside;left;exact A|]]].
apply(witness_pool_fresh s t h hp out sec live kinds 56 ret extension_block Pool Fresh);
[cbn;lia|exact HBase|exact HAl|exact Tag| |rewrite C16;cbn;lia| |intros off Key;discriminate Key].
- cbn[stored_edges];rewrite L48;cbn[theWord];destruct Ch as[Z|I];[now left|right;left;exact I].
- rewrite L48;cbn[theWord];intro Eq;subst child;destruct Ch as[Z|I];[exact(Nz Z)|pose proof(proj1 Blocks hp I);pose proof(trie_minimum_block(kinds hp));lia].
Qed.
(* A pool grown above hp, with r a live child of it. *)








(* The end of the leaf split: an extension over the new branch when the shared prefix is nonempty. *)


Lemma load_field_word {F}(s:state 64 F) key n off:
has_word s key n ->memaddrs s(n+n2w off)%w ->
eval s(panLang.Load One(Op asm.Add[Var Local key;panLang.Const(n2w off)]))=Some(ValWord(theWord(memory s(n+n2w off)%w))).
Proof.
intros K D;pose proof(increment_eval _ _ _ (n2w off)K)as E;unfold increment in E.
set(a:=Op asm.Add[Var Local key;panLang.Const(n2w off)])in *.
cbn [eval];rewrite E;cbn [ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _) as[Ok|Bad];[destruct(memory s(n+n2w off)%w);reflexivity|contradiction].
Qed.
(* The mismatch arm of _insert_into_leaf: a branch over the old leaf's suffix and the inserted suffix,
   under an extension for a nonempty shared prefix. *)
End Qz1268.

Module Qz1269.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qza0 Qz5e Qz61 Qz5f Qz4b Qzc3f Qzc52 Qz99 Qz9b Qz63 Qz46 Qz8d0 Qz3 Qz1 Qz17 Qz8d4 Qz89a Qz8db Qzc01 Qz39b Qz40c Qz1b Qz3c Qz159 Qzdb Qz162 Qz366 Qz5 Qz29f.
Import Parameters.
Import Qza0 Qzb4 Qzc4f Qzc3e Qzc50 Qzc3d Qzc3c Qz46 Qz17 Qz1 Qz49.
Import Qzc53 Qzc54 Qz1257 Qz1248.
Import Qz125d Qz909 Qz87c Qz895 Qz125b Qz337 Qz36c Qz8b Qz125e Qz54c Qz6be Qz6bc.
Import Qzc58 Qz9e Qz9a Qz1260 Qz1261 Qz125f Qz908.
Import Qz1263 Qz90e Qz1037 Qz1249 Qz1266 Qz1268 Qz1264 Qz1265 Qz90d Qz899 Qz63 Qz626 Qz625 Qz162 Qz427 Qz40c Qz1258 Qz7e Qz1d Qz3c Qz8a1 Qz1a3 Qzb55 Qz124a Qz19d.
Open Scope N_scope.
Local Opaque evaluate.
(* Key slices carried by the witness setter: a nibble slice below the floor, disjoint from the live blocks and
   above the key workspace. *)
Inductive path_region :=
| AboveAddress (low:N)
| OutsideInterval (low left right:N)
| InheritedOrFresh (floor:N) (inherited:N->Prop).
Coercion AboveAddress : N >-> path_region.
Definition path_allowed region address:Prop:=match region with
| AboveAddress low=>low<=address
| OutsideInterval low left_edge right_edge=>low<=address /\(address<left_edge \/right_edge<=address)
| InheritedOrFresh floor inherited=>inherited address \/ floor<=address
end.
Definition path_fresh_floor region:=match region with
| AboveAddress low=>low
| OutsideInterval low _ right_edge=>N.max low right_edge
| InheritedOrFresh floor _=>floor
end.
Lemma path_allowed_fresh region x:path_fresh_floor region<=x ->path_allowed region x.
Proof. destruct region;cbn;intros;try lia;right;assumption. Qed.

Definition witness_key_slice {F}(s:state 64 F) floor lo(live:word 64->Prop) kinds(key len:word 64):=
(len=n2w 0 \/nibble_slice s key len floor) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell live kinds) /\
(forall a,nibble_cells key(w2n len)a ->path_allowed lo(w2n a)).
Definition witness_paths {F}(s:state 64 F) floor lo live kinds:=separated_graph_paths s floor live kinds /\
(forall n,live n ->path_block(kinds n) ->forall key len,
memory s(n+n2w 32)%w=panSem.Word key ->memory s(n+n2w 40)%w=panSem.Word len ->
forall a,nibble_cells key(w2n len)a ->path_allowed lo(w2n a)).
Lemma witness_paths_slice {F}(s:state 64 F) floor lo live kinds n:
witness_paths s floor lo live kinds ->live n ->path_block(kinds n) ->
exists key len,memory s(n+n2w 32)%w=panSem.Word key /\memory s(n+n2w 40)%w=panSem.Word len /\witness_key_slice s floor lo live kinds key len.
Proof.
intros(Sep & Up) In Pb;destruct(Sep n In Pb)as(key & len & P & L & Sl & Dj).
exists key,len;split;[exact P|split;[exact L|split;[exact Sl|split;[exact Dj|exact(Up n In Pb key len P L)]]]].
Qed.
(* Writes confined to live cells away from path headers, or above the floor. *)
Lemma witness_key_slice_writes {F}(s t:state 64 F) floor lo live kinds key len:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->live_node_cell live kinds a \/floor<=w2n a) ->
witness_key_slice s floor lo live kinds key len ->witness_key_slice t floor lo live kinds key len.
Proof.
intros Cap D Be W(Sl & Dj & Up);split;[exact(slice_writes s t key len floor live kinds Cap D Be W Sl Dj)|exact(conj Dj Up)].
Qed.
Lemma witness_paths_writes {F}(s t:state 64 F) floor lo live kinds:
floor<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->live_node_cell live kinds a \/floor<=w2n a) ->
(forall n,live n ->path_block(kinds n) ->memory t(n+n2w 32)%w=memory s(n+n2w 32)%w /\memory t(n+n2w 40)%w=memory s(n+n2w 40)%w) ->
witness_paths s floor lo live kinds ->witness_paths t floor lo live kinds.
Proof.
intros Cap D Be W H(Sep & Up);split;[exact(paths_writes s t floor live kinds Cap D Be W H Sep)|].
intros n In Pb key len P L;destruct(H n In Pb)as(H32 & H40);rewrite H32 in P;rewrite H40 in L;exact(Up n In Pb key len P L).
Qed.
(* Growth above an aligned old heap pointer: old slices stay, at the new floor and against the grown pool. *)
Lemma witness_key_slice_grow {F}(s t:state 64 F)(hp next:word 64) lo live kinds more ks key len:
aligned 3 hp ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
witness_key_slice s(w2n hp)lo live kinds key len ->witness_key_slice t(w2n next)lo more ks key len.
Proof.
intros Al G D Be Old Fresh Same(Sl & Dj & Up).
destruct(slice_survives s t hp next key len live kinds more ks Al G D Be Old Fresh Same Sl Dj)as(Sl' & Dj').
exact(conj Sl'(conj Dj' Up)).
Qed.
Lemma witness_paths_grow {F}(s t:state 64 F)(hp next:word 64) lo live kinds more ks:
aligned 3 hp ->w2n hp<=w2n next ->trie_blocks(w2n hp)live kinds ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall n,more n ->live n \/w2n hp<=w2n n) ->(forall n,live n ->ks n=kinds n) ->
(forall n,more n ->~live n ->path_block(ks n) ->exists key len,memory t(n+n2w 32)%w=panSem.Word key /\memory t(n+n2w 40)%w=panSem.Word len /\
witness_key_slice t(w2n next)lo more ks key len) ->
witness_paths s(w2n hp)lo live kinds ->witness_paths t(w2n next)lo more ks.
Proof.
intros Al G Blocks D Be Old Fresh Same New Paths.
pose proof(w2n_lt hp)as HpL.
assert(Hd:forall n o,live n ->path_block(kinds n) ->o<=40 ->memory t(n+n2w o)%w=memory s(n+n2w o)%w).
{ intros n o In Pb O;pose proof(proj1 Blocks n In)as Fit.
assert(48<=trie_block_bytes(kinds n))by(destruct Pb as[E|E];rewrite E;cbn;lia).
apply Old;rewrite frame_slot_offset by lia;lia. }
split.
- intros n Mn Pb;destruct(classical_dec(live n))as[In|Out].
+ rewrite Same in Pb by exact In.
destruct(witness_paths_slice s(w2n hp)lo live kinds n Paths In Pb)as(key & len & P & L & Ks).
destruct(witness_key_slice_grow s t hp next lo live kinds more ks key len Al G D Be Old Fresh Same Ks)as(Sl & Dj & _).
exists key,len;rewrite(Hd n 32 In Pb ltac:(lia)),(Hd n 40 In Pb ltac:(lia));exact(conj P(conj L(conj Sl Dj))).
+ destruct(New n Mn Out Pb)as(key & len & P & L & Sl & Dj & _);exists key,len;exact(conj P(conj L(conj Sl Dj))).
- intros n Mn Pb key len P L;destruct(classical_dec(live n))as[In|Out].
+ rewrite Same in Pb by exact In.
rewrite(Hd n 32 In Pb ltac:(lia))in P;rewrite(Hd n 40 In Pb ltac:(lia))in L.
exact(proj2 Paths n In Pb key len P L).
+ destruct(New n Mn Out Pb)as(key' & len' & P' & L' & _ & _ & Up).
rewrite P in P';injection P' as <-;rewrite L in L';injection L' as <-;exact Up.
Qed.
(* Sub-slices: a suffix and a prefix of a carried slice are carried. *)
Lemma witness_key_slice_suffix {F}(s:state 64 F) floor lo live kinds key len off:
floor<dimword 64 ->witness_key_slice s floor lo live kinds key len ->off<=w2n len ->
witness_key_slice s floor lo live kinds(key+n2w off)%w(n2w(w2n len-off)).
Proof.
intros Cap(Sl & Dj & Up) Off.
assert(Sub:forall a,nibble_cells(key+n2w off)%w(w2n(n2w(w2n len-off):word 64))a ->nibble_cells key(w2n len)a).
{ intros a(i & I & ->);rewrite w2n_n2w,N.mod_small in I by(pose proof(w2n_lt len);lia).
exists(off+i);split;[lia|f_equal;rewrite <-word_add_n2w;word_ring]. }
split;[|split;[intros a C L;exact(Dj a(Sub a C)L)|intros a C;exact(Up a(Sub a C))]].
destruct Sl as[Z|S];[left;subst len;change(w2n(n2w 0:word 64))with 0 in Off|right;exact(nibble_slice_suffix s key len floor off Cap S Off)].
assert(off=0)by lia;subst off;reflexivity.
Qed.
Lemma witness_key_slice_prefix {F}(s:state 64 F) floor lo live kinds key len pl:
witness_key_slice s floor lo live kinds key len ->w2n pl<=w2n len ->witness_key_slice s floor lo live kinds key pl.
Proof.
intros(Sl & Dj & Up) Le.
assert(Sub:forall a,nibble_cells key(w2n pl)a ->nibble_cells key(w2n len)a)by(intros a(i & I & ->);exists i;split;[lia|reflexivity]).
split;[|split;[intros a C L;exact(Dj a(Sub a C)L)|intros a C;exact(Up a(Sub a C))]].
destruct Sl as[Z|(Fit & Pre)].
- left;subst len;change(w2n(n2w 0:word 64))with 0 in Le;rewrite <-(n2w_w2n pl);f_equal;lia.
- right;split;[lia|intros j J;apply Pre;lia].
Qed.
(* A fresh block at the old heap pointer: old paths grow; a fresh path block brings a carried slice. *)
Lemma witness_paths_fresh {F}(s t:state 64 F)(hp next:word 64) lo live kinds k:
aligned 3 hp ->w2n hp+trie_block_bytes k<=w2n next ->trie_blocks(w2n hp)live kinds ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a<w2n hp ->memory t a=memory s a) ->
(path_block k ->exists key len,memory t(hp+n2w 32)%w=panSem.Word key /\memory t(hp+n2w 40)%w=panSem.Word len /\
witness_key_slice s(w2n hp)lo live kinds key len) ->
witness_paths s(w2n hp)lo live kinds ->witness_paths t(w2n next)lo(fun x=>live x \/x=hp)(extended_kind kinds hp k).
Proof.
intros Al Room Blocks D Be Below New Paths.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Below;lia).
assert(Fresh:forall n,(live n \/n=hp) ->live n \/w2n hp<=w2n n)by(intros n[I| ->];[now left|right;lia]).
assert(Same:forall n,live n ->extended_kind kinds hp k n=kinds n).
{ intros n I;unfold extended_kind;destruct(decide(n=hp))as[->|];[pose proof(proj1 Blocks hp I);pose proof(trie_minimum_block(kinds hp));lia|reflexivity]. }
apply(witness_paths_grow s t hp next lo live kinds _ _ Al ltac:(pose proof(trie_minimum_block k);lia) Blocks D Be Old Fresh Same);[|exact Paths].
intros n[I| ->]Out Pb;[contradiction|].
unfold extended_kind in Pb;destruct(decide(hp=hp))as[_|No];[|contradiction].
destruct(New Pb)as(key & len & P & L & Ks);exists key,len;split;[exact P|split;[exact L|]].
exact(witness_key_slice_grow s t hp next lo live kinds _ _ key len Al ltac:(pose proof(trie_minimum_block k);lia) D Be Old Fresh Same Ks).
Qed.
Theorem witness_new_leaf_paths {F}(start s t:state 64 F) h hp out sec live kinds nib nlen vp vl ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_node_new_leaf)s ->
witness_pool_at s h hp out sec live kinds ->setter_value hp h kinds live vp vl ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")nlen ->has_word s(strlit "vptr")vp ->has_word s(strlit "vlen")vl ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds nib nlen ->
evaluate(function_body guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
witness_paths t(w2n(heap_next hp(n2w 64)))lo(fun x=>live x \/x=hp)(extended_kind kinds hp leaf_block).
Proof.
intros M B At Pool V Ni Nl Vp Vn Paths Ks E.
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_leaf) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
destruct(witness_pool_new_leaf start s t h hp out sec live kinds nib nlen vp vl ret M B At Pool V Ni Nl Vp Vn E)as(_ & _ & Below & Pool').
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(published_leaf_key_fields s t hp nib nlen vp vl ret C Ptr HLim Ni Nl Vp Vn E)as(K32 & K40).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Be & _).
pose proof Pool' as(_ & _ & _ & _ & _ & _ & Blocks' & _).
apply(witness_paths_fresh s t hp _ lo live kinds leaf_block HAl);[|exact Blocks|exact D|exact Be|exact Below| |exact Paths].
- pose proof(proj1 Blocks' hp(or_intror eq_refl))as X;unfold extended_kind in X;destruct(decide _)as[_|No];[exact X|contradiction].
- intros _;exists nib,nlen;exact(conj K32(conj K40 Ks)).
Qed.
Theorem witness_new_branch_paths {F}(start s t:state 64 F) h hp out sec live kinds ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_node_new_branch)s ->
witness_pool_at s h hp out sec live kinds ->witness_paths s(w2n hp)lo live kinds ->
evaluate(function_body guestFn_node_new_branch,s)=(Some(panSem.Return ret),t) ->
witness_paths t(w2n(heap_next hp(n2w 176)))lo(fun x=>live x \/x=hp)(extended_kind kinds hp branch_block).
Proof.
intros M B At Pool Paths E.
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_branch) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
destruct(witness_pool_new_branch start s t h hp out sec live kinds ret M B At Pool E)as(_ & _ & Below & _ & Pool').
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Be & _).
pose proof Pool' as(_ & _ & _ & _ & _ & _ & Blocks' & _).
apply(witness_paths_fresh s t hp _ lo live kinds branch_block HAl);[|exact Blocks|exact D|exact Be|exact Below| |exact Paths].
- pose proof(proj1 Blocks' hp(or_intror eq_refl))as X;unfold extended_kind in X;destruct(decide _)as[_|No];[exact X|contradiction].
- intros[Pb|Pb];discriminate Pb.
Qed.
Theorem witness_new_ext_paths {F}(start s t:state 64 F) h hp out sec live kinds nib len child ret lo:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start(function_body guestFn_node_new_ext)s ->
witness_pool_at s h hp out sec live kinds ->live_child live child ->
has_word s(strlit "nib")nib ->has_word s(strlit "nlen")len ->has_word s(strlit "child")child ->
witness_paths s(w2n hp)lo live kinds ->witness_key_slice s(w2n hp)lo live kinds nib len ->
evaluate(function_body guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
witness_paths t(w2n(heap_next hp(n2w 56)))lo(fun x=>live x \/x=hp)(extended_kind kinds hp extension_block).
Proof.
intros M B At Pool Ch Ni Nl Nc Paths Ks E.
destruct(node_alloc_site_heap start s (function_body guestFn_node_new_ext) M B eq_refl At) as(hp' & Ptr & HBase & HLim & HAl).
pose proof Pool as(Hp & _ & _ & _ & _ & _ & Blocks & _);unfold heap_ptr_at in Hp;rewrite Ptr in Hp;injection Hp as ->.
destruct(witness_pool_new_ext start s t h hp out sec live kinds nib len child ret M B At Pool Ch Ni Nl Nc E)as(Ret & _ & Below & Pool').
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(extension_header_fields s t nib len child ret C Ni Nl Nc E)as(q & Rq & _ & _ & K32 & K40 & _).
rewrite Ret in Rq;injection Rq as <-.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Be & _).
pose proof Pool' as(_ & _ & _ & _ & _ & _ & Blocks' & _).
apply(witness_paths_fresh s t hp _ lo live kinds extension_block HAl);[|exact Blocks|exact D|exact Be|exact Below| |exact Paths].
- pose proof(proj1 Blocks' hp(or_intror eq_refl))as X;unfold extended_kind in X;destruct(decide _)as[_|No];[exact X|contradiction].
- intros _;exists nib,len;exact(conj K32(conj K40 Ks)).
Qed.
(* In-place writes of the setter rows touch only non-header words of a live node. *)
Lemma witness_paths_node_writes {F}(s t:state 64 F)(hp n:word 64) lo live kinds (os:list N):
trie_blocks(w2n hp)live kinds ->live n ->(forall o,List.In o os ->o+8<=trie_block_bytes(kinds n) /\(path_block(kinds n) ->o<>32 /\o<>40)) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,memory t a<>memory s a ->exists o,List.In o os /\a=(n+n2w o)%w) ->
witness_paths s(w2n hp)lo live kinds ->witness_paths t(w2n hp)lo live kinds.
Proof.
intros Blocks In Os D Be W Paths;pose proof(w2n_lt hp)as HpL.
assert(Os1:forall o,List.In o os ->o+8<=trie_block_bytes(kinds n))by(intros o I;exact(proj1(Os o I))).
pose proof(node_field_keep hp n live kinds os(memory s)(memory t)Blocks In Os1 W)as Field.
apply(witness_paths_writes s t(w2n hp)lo live kinds HpL D Be);[|intros k Ik Pb|exact Paths].
- intros a Ch;left;destruct(W a Ch)as(o & I & ->);exists n;split;[exact In|].
pose proof(proj1 Blocks n In);pose proof(Os1 o I);rewrite frame_slot_offset by lia;lia.
- assert(R:48<=trie_block_bytes(kinds k))by(destruct Pb as[E|E];rewrite E;cbn;lia).
split;apply Field;try exact Ik;try lia;(destruct(decide(k=n))as[->|Ne];[right;intro I;destruct(Os _ I)as(_ & AB);destruct(AB Pb);lia|now left]).
Qed.
End Qz1269.

Module Qz126a.
Import Base.
Import words.
Import panSem.
Import Qz124b Qz124c Qz1249 Qz39b Qz908 Qz909 Qz1269 Qz46 Qz8d4.
Open Scope N_scope.
Theorem frame_path_region {F}(s t:state 64 F)h hp next out root sec live kinds region writes:
trie_blocks(w2n hp)live kinds ->witness_paths s(w2n hp)region live kinds ->
writes_within writes(memory s)(memory t) ->disjoint_cells(cells(witness_memory h hp kinds live))writes ->
witness_path_graph_at t h next out root sec live kinds ->witness_paths t(w2n next)region live kinds.
Proof.
intros Blocks(_ & Region) Change Nodes End;split.
- destruct End as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Sep & _);exact Sep.
- intros n In K key len P L;assert(Header:forall off,off=32 \/off=40 ->
memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros off O;apply Change;intro Hit;refine(Nodes _ _ Hit);exists n;split;[exact In|].
pose proof(proj1 Blocks n In)as Bound;destruct K as[E|E];rewrite E in Bound|-*;cbn[trie_block_bytes]in Bound|-*;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Header 32(or_introl eq_refl))in P;rewrite(Header 40(or_intror eq_refl))in L;exact(Region n In K key len P L).
Qed.
End Qz126a.

Module Qz126b.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz124b Qz124c Qz124d Qz1256 Qz39b Qz89f Qz1249 Qz1035 Qz89c Qz46 Qz8d4 Qz162 Qz19d Qz5 Qz3 Qz1 Qz90e.
Open Scope N_scope.

Import Qz1269 Qz126a.
Theorem replay_account_encoder_region {F}(s t:state 64 F)h hp out root sec live kinds dst ret region:
code s=guest_table ->has_word s(strlit "out")dst ->w2n dst+134<=dimword 64 ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
replay_buffer_away s h hp root sec live kinds (fun a=>w2n dst<w2n a+8 /\w2n a<w2n dst+110) ->
evaluate(function_body guestFn_encode_account,s)=(Some(panSem.Return ret),t) ->
witness_path_graph_at t h hp out root sec live kinds /\witness_paths t(w2n hp)region live kinds /\exists n,1<=n<=110 /\ret=ValWord(n2w n).
Proof.
intros C Dest Room Graph Zone (Nodes & Handle & Slices) Run.
pose proof Graph as(Hp & Hash & Size & Low & Above & _ & Blocks & _ & _ & _ & _ & _ & Keys).
assert(Cap:w2n out+32<=dimword 64)by(unfold key_workspace_end in Low;pose proof(w2n_lt h);lia).
destruct(returning_account_encoder_result s t dst ret C Dest Room
ltac:(intros scratch Binding;change(FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord scratch))in Binding;
rewrite Hash in Binding;injection Binding as <-;exact Cap)Run)as(scratch & Binding & (Globals & Words) & Width).
change(FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord scratch))in Binding;rewrite Hash in Binding;injection Binding as <-.

set(writes:=fun a:word 64=>(w2n dst<w2n a+8 /\w2n a<w2n dst+110) \/w2n a<key_workspace_end out).
assert(Changed:writes_within writes(memory s)(memory t)).
{ intros a Safe;apply Words;unfold writes,key_workspace_end in Safe;lia. }
assert(Nc:disjoint_cells(cells(witness_memory h hp kinds live))writes).
{ intros a A [Buf|Small];[exact(Nodes a A Buf)|].
destruct A as(n & In & L & R);specialize(Above n In);lia. }
assert(End:witness_path_graph_at t h hp out root sec live kinds).
{ refine(witness_paths_frame_writes s t h hp hp out root sec live kinds _ _ writes Graph _ (N.le_refl _) _ Run Changed Nc _ _).
- unfold heap_ptr_at in *;now rewrite Globals.
- now rewrite Globals.
- intros a A [Buf|Small];[exact(Handle a A Buf)|].
destruct A as[->| ->];[lia|rewrite frame_slot_offset in Small by(pose proof(w2n_lt hp);lia);lia].
- intros a A [Buf|Small];[exact(Slices a A Buf)|].
destruct A as(n & key & len & In & Pb & P & L & Cell);pose proof(Keys n In Pb key len P L a Cell);lia.
}
split;[exact End|split;[|exact Width]].
exact(frame_path_region s t h hp hp out root sec live kinds region writes Blocks Zone Changed Nc End).
Qed.
End Qz126b.

Module Qz126c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz124b Qz1249 Qz39b Qz89c Qz895 Qz908 Qz90e Qz909 Qz1035 Qz63 Qz8d4 Qz46 Qz162 Qz1037 Qz89f.
Open Scope N_scope.

Import Ast.
Import Qz5 Qz3 Qz1 Qz19d.
Import alignment.
Import panLang.
Import panProps.
Import Qz124e Qz1250 Qz7e Qz124d Qz4b.
Local Opaque evaluate guest_table.
Local Example account_decl:FLOOKUP guest_table(strlit "encode_account")=Some(
[(strlit "nonce",One);(strlit "balance",Comb[One;One;One;One]);(strlit "storage_root",One);
(strlit "code_hash",One);(strlit "out",One)],(function_body guestFn_encode_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example alloc_decl:FLOOKUP guest_table(strlit "alloc")=Some([(strlit "n",One)],(function_body guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.

Import Qz1252 Qz124a.
Import Qz126b Qz126a Qz1269 Qz89f.
Theorem allocated_account_region {F}(s t last:state 64 F)
h hp out root sec live kinds key a als art val args body ls rt ret region:
code s=guest_table ->w2n hp<=w2n heap_limit ->aligned 3 hp ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
Qz7e.entry_call s(strlit "alloc")[Const(n2w 128)]a als art ->
evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->
let bound:=set_var key val(set_locals(locals s)t) in
List.nth_error args 4=Some(Var Local key) ->
Qz7e.entry_call bound(strlit "encode_account")args body ls rt ->
evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->
val=ValWord hp /\witness_path_graph_at last h (heap_next hp(n2w 128)) out root sec live kinds /\
witness_paths last(w2n(heap_next hp(n2w 128)))region live kinds /\exists bytes,1<=bytes<=110 /\ret=ValWord(n2w bytes) /\
setter_value(heap_next hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros C Lim Al Graph Zone Alloc Run bound Arg Enter Enc.
destruct(checked_scalar_call_argument s _ _ a als art _ _ _ 0%nat _ _ C Alloc alloc_decl eq_refl eq_refl)
as(n & -> & Eq & Narg).
change(Some(ValWord(n2w 128))=Some(ValWord n))in Eq;injection Eq as <-.
set(en:=set_locals als(dec_clock s))in *.
destruct(returning_replay_buffer en t h hp out root sec live kinds _ val C Lim Narg Graph Run)
as(Return & Fit & New & _).
pose proof(allocated_window_away en t h hp out root sec live kinds _ val C Lim Al Narg Graph Run)as(Nodes & Hdr & Paths).
assert(Cb:code bound=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(checked_scalar_call_argument bound _ args body ls rt _ _ _ 4%nat _ _ Cb Enter account_decl eq_refl Arg)
as(dst & -> & E & Dst).
change(FLOOKUP(locals s |+ (key,val))key=Some(ValWord dst))in E;rewrite FLOOKUP_UPDATE in E;destruct(decide(key=key))in E;[rewrite Return in E;injection E as <-|contradiction].
set(z:=set_locals ls(dec_clock bound))in *.
assert(Away:replay_buffer_away z h (heap_next hp(n2w 128))root sec live kinds
(fun addr=>w2n hp<w2n addr+8 /\w2n addr<w2n hp+110)).
{ split;[intros addr In (W & _);exact(Nodes addr In W)|split].
- intros addr In (W & _);exact(Hdr addr In W).
- intros addr In (W & _);exact(Paths addr In W). }
assert(Room:w2n hp+134<=dimword 64)by(assert(w2n heap_limit+134<dimword 64)by(vm_compute;reflexivity);lia).
destruct(heap_alloc_return en t _ val C Narg Run)as(base & _ & _ & _ & _ & Mem & _).
assert(After:witness_paths z(w2n(heap_next hp(n2w 128)))region live kinds).
{ destruct Graph as(_ & _ & _ & _ & _ & _ & Blocks & _).
refine(frame_path_region en z h hp _ out root sec live kinds region (fun _=>False) Blocks Zone _ _ New).
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad. }
destruct(replay_account_encoder_region z last h _ out root sec live kinds hp ret region Cb Dst Room New After Away Enc)
as(End & ZoneEnd & used & Width & Ret).
split;[exact Return|split;[exact End|split;[exact ZoneEnd|]]].
exists used;split;[exact Width|split;[exact Ret|]].
apply(allocated_setter_value en t h hp out root sec live kinds _ val _ C Lim Al Narg Graph Run).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(w2n(n2w 128:word 64))with 128;lia.
Qed.
End Qz126c.

Module Qz126d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1247 Qz100d Qz126c Qz7e Qz31f Qz5 Qz3 Qz4b Qz124b Qz162 Qz19d.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Definition enc_args(p:prog 64):option(list(exp 64)):=
match p with DecCall _ _ f args _ | Call _ f args=>if bool_decide(f=strlit "encode_account")then Some args else None|_=>None end.
Definition clear_enc p:=match enc_args p with None=>true|_=>false end.
Definition alloc128 sh f (args:list(exp 64)):=
match sh,args with One,[Const n]=>bool_decide(f=strlit "alloc") && (w2n n=?128)%N|_,_=>false end.
Definition dst_key key(xs:list(exp 64)):=match List.nth_error xs 4 with
|Some(Var Local x)=>bool_decide(x=key)|_=>false end.

Lemma alloc128_spec sh f args:alloc128 sh f args=true ->
sh=One /\f=strlit "alloc" /\args=[Const(n2w 128)].
Proof.
destruct sh;try discriminate;destruct args as[|a rest];[discriminate|].
destruct a;try discriminate;destruct rest;[|discriminate].
cbn[alloc128];intros H;apply andb_true_iff in H as(F & N).
apply bool_decide_spec in F;apply N.eqb_eq in N.
split;[reflexivity|split;[exact F|]];rewrite <-N,n2w_w2n;reflexivity.
Qed.
Lemma dst_key_spec key xs:dst_key key xs=true ->List.nth_error xs 4=Some(Var Local key).
Proof.
unfold dst_key;destruct(List.nth_error xs 4)as[e|];[|discriminate].
destruct e;try discriminate;destruct v;try discriminate;intro E;apply bool_decide_spec in E;now subst.
Qed.
Definition enc_parent(p:prog 64):bool:=
match p with
| Seq l r|If _ l r=>clear_enc l &&clear_enc r
| While _ b|Dec _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>clear_enc b
| DecCall key sh f args b=>match enc_args b with None=>true|Some xs=>
alloc128 sh f args &&dst_key key xs end
|_=>true end.
Example replay_enc_parents:forallb enc_parent(subs replay)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem replay_encoder_origin {F}(en caller:state 64 F)site xs:
lreach replay en site caller ->calls_here site(strlit "encode_account")xs ->
exists s key a ls rt val t,
lreach replay en(DecCall key One(strlit "alloc")[Const(n2w 128)]site)s /\
Qz7e.entry_call s(strlit "alloc")[Const(n2w 128)]a ls rt /\
evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\
caller=set_var key val(set_locals(locals s)t) /\List.nth_error xs 4=Some(Var Local key).
Proof.
intros Path Here.
assert(E:enc_args site=Some xs)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(Root:enc_args replay=None)by reflexivity.
inversion Path as[|p s q u Prior Edge];subst;[congruence|].
pose proof(proj1(forallb_forall _ _) replay_enc_parents p (lreach_sub _ _ _ _ Prior))as Check.
destruct Edge;cbn[enc_parent]in Check;unfold clear_enc in Check.
- rewrite E in Check;discriminate.
- rewrite E in Check;discriminate.
- apply andb_true_iff in Check as[_ R];rewrite E in R;discriminate.
- destruct(negb _)in E;apply andb_true_iff in Check as[L R];[rewrite E in L|rewrite E in R];discriminate.
- rewrite E in Check;discriminate.
- discriminate E.
- rewrite E in Check;discriminate.
- rewrite E in Check;apply andb_true_iff in Check as[Binding Arg].
apply alloc128_spec in Binding as(-> & -> & ->).
exists s,key,body,ls,rt,val,u;repeat split;try assumption;now apply dst_key_spec.
Qed.

Import Parameters.
Import Qz1d Qz1a3 Qz5e3 Qz43b Qz43c Qz434 Qz2f4 Qz17 Qz2ff Qz46a Qz5f.

Definition account_alloc(p:prog 64):=match p with
|DecCall _ sh f xs _=>alloc128 sh f xs|_=>false end.
Example account_alloc_checked:
forallb(excluded_entry account_alloc writer_family)(functions guestAst)=true /\
forallb(excluded_entry account_alloc init_only)(functions guestAst)=true /\
excludes_site account_alloc init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz126d.

Module Qz126e.
Import Base Classical.
Import panLang.
Import panSem.
Import Qz100d.

Fixpoint inside_mark (mark target:prog 64->bool)(p:prog 64):bool:=
if mark p then true else negb(target p) &&
match p with
|Seq a b|If _ a b=>inside_mark mark target a &&inside_mark mark target b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>inside_mark mark target b
|_=>true end.

Theorem lexical_enclosing_site {F} mark target root(en s:state 64 F)p:
inside_mark mark target root=true ->lreach root en p s ->target p=true ->
exists q t,mark q=true /\lreach root en q t /\lreach q t p s.
Proof.
intros Check At Is.
assert(Track:inside_mark mark target p=true \/exists q t,mark q=true /\lreach root en q t /\lreach q t p s).
{ clear Is;induction At as[|a x b y Prior IH Edge];[now left|].
destruct IH as[Pass|(q & t & Name & Visit & Tail)].
2:{ right;exists q,t;exact(conj Name(conj Visit(lrs _ _ _ _ _ _ Tail Edge))). }
destruct(mark a)eqn:Hit.
{ right;exists a,x;split;[exact Hit|split;[exact Prior|exact(lrs _ _ _ _ _ _ (lr0 _ _) Edge)]]. }
left;pose proof Pass as Full;destruct Edge;cbn[inside_mark]in Pass;rewrite Hit in Pass;apply andb_true_iff in Pass as(_ & Body).
- exact Body.
- apply andb_true_iff in Body;tauto.
- apply andb_true_iff in Body;tauto.
- apply andb_true_iff in Body;destruct(negb _);tauto.
- exact Body.
- exact Full.
- exact Body.
- exact Body. }
destruct Track as[Pass|Done];[|exact Done].
destruct(mark p)eqn:Hit;[exists p,s;exact(conj Hit(conj At(lr0 _ _)))|].
destruct p;cbn[inside_mark]in Pass;rewrite Hit,Is in Pass;discriminate.
Qed.
End Qz126e.

Module Qz126f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz126d Qz126c Qz124a Qz124b Qz4b Qz1 Qz162 Qz7e Qz100d Qz1247 Qz100e Qzfb8 Qz126e Qz1d Qz1a3 Qz31f Qz5e3 Qz43b Qz434 Qz43c Qz17 Qz5 Qz3 Qz19d.
Open Scope N_scope.
Local Abbreviation replay:=(function_body guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition account_insert_site addr buf len:prog 64:=Call(Some(None,None))(strlit "mpt_set")
[loc "state_mpt";addr;Const(n2w 20);Var Local buf;Var Local len].
Local Definition account_target(p:prog 64):=match p with
|Call _ f [Var Local k;_;_;Var Local b;Var Local n]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "state_mpt")
|_=>false end.
Local Definition encoder_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_account")|_=>false end.
Local Example marked_encoders:inside_mark encoder_mark account_target replay=true.
Proof. vm_compute;reflexivity. Qed.

Import Qz1269 Qz89f.
Theorem replay_account_insert_region {F}(start en caller:state 64 F)addr buf len:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->
lreach replay en(account_insert_site addr buf len)caller ->
exists s site hp,lreach replay en(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)s /\heap_ptr_at s hp /\
forall h out root sec live kinds region,has_word s(strlit "state_mpt")h ->
witness_path_graph_at s h hp out root sec live kinds ->witness_paths s(w2n hp)region live kinds ->
exists bytes,1<=bytes<=110 /\has_word caller buf hp /\has_word caller len(n2w bytes) /\
has_word caller(strlit "state_mpt")h /\ witness_path_graph_at caller h(heap_next hp(n2w 128))out root sec live kinds /\
witness_paths caller(w2n(heap_next hp(n2w 128)))region live kinds /\
setter_value(heap_next hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros M Base Visit Hit.
destruct(lexical_enclosing_site encoder_mark account_target replay en caller _ marked_encoders Hit eq_refl)
as(q & u & Mark & At & Route).
assert(Seen:List.In q(List.filter encoder_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
let two:=eval vm_compute in (List.filter encoder_mark(subs replay)) in change(List.In q two)in Seen.
destruct Seen as[<-|[<-|[]]].
all:
destruct(lreach_first _ _ _ _ Route)as[(Bad & _)|(next & st & Edge & Tail)];try discriminate Bad;
inversion Edge;subst;
destruct(lreach_plain2 _ _ _ _ _ _ Tail)as(E & ->);
injection E as Ea Eb El;subst addr buf len;
match type of At with lreach _ _ ?site _ =>
destruct(replay_encoder_origin en u site _ At (conj eq_refl eq_refl))
as(s & key & a & als & art & ptr & t & Parent & Alloc & Returns & -> & Operand)
end;
cbn in Operand;injection Operand as <-;
pose proof(reached_trans _ _ _ _ _ _ Visit(lreach_reached _ _ _ _ Parent))as Reach;
destruct account_alloc_checked as(W & I & Init);
match type of Parent with lreach _ _ ?parent _ =>
destruct(source_selected_heap account_alloc W I Init eq_refl eq_refl start s parent M Base eq_refl Reach)
as(hp & Heap & _ & Lim & Al)
end;
do 3 eexists;split;[exact Parent|split;[exact Heap|]];intros h out root sec live kinds region Handle Graph Zone;
match goal with
| Enter:Qz7e.entry_call _ _ ?xs ?body ?ls ?rt, Run:evaluate(?body,_)=(Some(panSem.Return ?rv),?last) |- _ =>
destruct(allocated_account_region s t last h hp out root sec live kinds _ a als art ptr xs body ls rt rv region
(path_code _ _ (proj1 M) _ _ Reach) Lim Al Graph Zone Alloc Returns eq_refl Enter Run)
as(Ptr & GraphEnd & ZoneEnd & bytes & Width & Ret & Value)
end;
exists bytes;split;[exact Width|];split;[|split;[|split;[|exact(conj GraphEnd(conj ZoneEnd Value))]]];
unfold has_word in *;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;first[exact Handle|now rewrite Ptr|now rewrite Ret].
Qed.
Theorem replay_account_insert_value {F}(start en caller:state 64 F)addr buf len:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start replay en ->
lreach replay en(account_insert_site addr buf len)caller ->
exists s site hp,lreach replay en(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)s /\heap_ptr_at s hp /\
forall h out root sec live kinds,has_word s(strlit "state_mpt")h ->
witness_path_graph_at s h hp out root sec live kinds ->
exists bytes,1<=bytes<=110 /\has_word caller buf hp /\has_word caller len(n2w bytes) /\
has_word caller(strlit "state_mpt")h /\ witness_path_graph_at caller h(heap_next hp(n2w 128))out root sec live kinds /\
setter_value(heap_next hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros M B Visit Site.
destruct(replay_account_insert_region start en caller addr buf len M B Visit Site)as(s & site & hp & At & Heap & Value).
exists s,site,hp;split;[exact At|split;[exact Heap|]];intros h out root sec live kinds H Graph.
assert(Zone:witness_paths s(w2n hp)(key_workspace_end out)live kinds).
{ destruct Graph as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Paths);exact Paths. }
destruct(Value h out root sec live kinds (AboveAddress(key_workspace_end out)) H Graph Zone)
as(n & Width & Ptr & Len & Handle & End & _ & Safe).
exists n;exact(conj Width(conj Ptr(conj Len(conj Handle(conj End Safe))))).
Qed.
End Qz126f.

Module Qz1270.
Import Base.
Import words.
Import panSem.
Import Qz124c.
Open Scope N_scope.
(* Every final path word is inherited or comes from an allocation after the buffer. *)
Definition replay_path_origins {F}(s t:state 64 F)(hp:word 64) live kinds more ks:Prop:=
forall a,witness_path_cells t more ks a ->witness_path_cells s live kinds a \/w2n hp<=w2n a.
End Qz1270.

Module Qz1271.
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
Import Qz8d7.
Import Qz90e Qz90f Qz90c.
Import alignment.
Import Qz908 Qz909 Qz895 Qz87e.
Import Qz124b Qz162 Qz1037 Qz1249 Qz124a Qz1265 Qz1270 Qz124c.
Theorem witness_key_binding_value {F}(start st before:state 64 F) handle hp out root sec live kinds vp vn:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start setter_body st ->
has_word st(strlit "m")handle ->witness_path_graph_at st handle hp out root sec live kinds ->setter_value hp handle kinds live vp vn ->
child_run setter_body st setter_root_site before ->
has_word before(strlit "m")handle /\exists next len,witness_path_graph_at before handle next out root sec live kinds /\
setter_value next handle kinds live vp vn /\
FLOOKUP(locals before)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len]) /\
key_workspace_end out<=w2n hp /\aligned 3 hp /\graph_key_buffer before(w2n next)live kinds hp len /\
w2n hp<=w2n next /\replay_path_origins st before hp live kinds live kinds.
Proof.
intros M B Site Hm (Hp & Out & Room & Low & Above & Apart & Blocks & Floor & Mem & Handle & Valid & Paths & Keys) Value Edge.
destruct(reached_setter_conversion start st M B Site) as(h & n & Ptr & Lim & K & Fit);unfold heap_ptr_at in Hp;rewrite Hp in Ptr;injection Ptr as <-.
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
assert(Wf:owned_below(witness_memory handle hp kinds live)hp /\hash_permissions(witness_memory handle hp kinds live)sponge_state_address sponge_pad_address out).
{ destruct(dv_memory_footprint hp kinds live out Blocks Above)as(Fd & Pd);split;[exact Fd|exact Pd]. }
destruct Wf as(Fw & Pw).
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fh Ph Handle Exec) as HandZ.
pose proof(Transfer _ C Hp Lim En Fit Layout Out OutBound Fw Pw Mem Exec) as MemZ.
destruct(trie_key_encoding entry z hp n val C Hp Lim En Fit Exec) as(hashed & More & (Ret & Next & NextCap & Slice) & _).
pose proof(full_globals_sound (strlit "mpt_hash_scratch") _ (preserves_key_sound _ 16) _ (proj2 key_preserves_workspaces) entry z _ C Exec) as HashG.
destruct(setter_site_heap start st setter_body M B eq_refl Site) as(actual & HH & _ & _ & Al);rewrite Hp in HH;injection HH as <-.
assert(Window:forall a,key_workspace_end out<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory st a).
{ intros a Lo Hi;set(frame:=word_points_to a(memory st a)).
assert(Foot:owned_below frame hp) by(intros x0 ->;exact Hi).
assert(Safe:hash_permissions frame sponge_state_address sponge_pad_address out).
{ apply above_key_workspace;intros x0 ->;exact Lo. }
exact(Transfer frame C Hp Lim En Fit Layout Out OutBound Foot Safe eq_refl Exec). }
set(next:=heap_next hp(n2w(2*key_words hashed n)))in *.
destruct(frame_existing_path_region entry z(key_workspace_end out)hp(w2n next)kinds live _ _ Al ltac:(lia)
Blocks Above Paths Keys Exec Window) as(New & High).
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hm|].
exists next,(n2w(2*key_words hashed n));split.
2:{ split;[apply(setter_value_grow hp next handle kinds kinds live live vp vn Value);auto;lia|].
split;[cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Ret;reflexivity|].
split;[lia|split;[exact Al|split]].
- apply(allocated_graph_key _ (w2n hp));[lia|exact Al|apply w2n_lt|exact Blocks|exact Slice].
- split;[lia|];intros addr(nd & sk & l & In & Kind & P & L & Cell);left;exists nd,sk,l.
assert(Field:forall off,off=32 \/off=40 ->memory z(nd+n2w off)%w=memory st(nd+n2w off)%w).
{ intros off Off;apply Window;pose proof(proj1 Blocks nd In)as Bound;pose proof(Above nd In);
destruct Kind as[E|E];rewrite E in Bound;cbn[trie_block_bytes]in Bound;
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
change(memory z(nd+n2w 32)%w=panSem.Word sk)in P;
change(memory z(nd+n2w 40)%w=panSem.Word l)in L;
rewrite(Field 32(or_introl eq_refl))in P;rewrite(Field 40(or_intror eq_refl))in L;auto. }
change(witness_path_graph_at z handle next out root sec live kinds).
split;[exact Next|split;[rewrite HashG;exact Out|]].
split;[lia|split;[exact Low|split;[exact Above|split;[exact Apart|]]]].
split;[destruct Blocks as(Fits & Sep);split;[intros n0 In;specialize(Fits n0 In);lia|exact Sep]|split;[exact Floor|]].
split;[apply(witness_memory_raise handle hp);[lia|exact MemZ]|exact(conj HandZ(conj Valid(conj New High)))].
Qed.
End Qz1271.

Module Qz1272.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc5c Qz199 Qz37b Qz5f Qz4b Qzc50 Qzc14 Qzc15 Qzc03 Qzc3e Qz162 Qz131 Qzc3f Qz49 Qz1b Qz1 Qz3 Qz5 Qz17 Qz159 Qz46 Qz3c Qz8c Qz7f Qz378 Qz89a Qz63.

Open Scope N_scope.
Import Qzc5d Qzc5c Qz1248 Qz1035 Qz427 Qz40c.
Local Opaque evaluate guest_table.

Local Lemma returning_cleanup_arguments {F} dst f args eid key cleanup cleanup_args tail (s t:state 64 F) out:
evaluate(Seq (panLang.Call (Some(Some(Local,dst),Some(eid,(key,releasing_handler eid key cleanup cleanup_args)))) f args) tail,s)=(Some(panSem.Return out),t) ->
exists vs pc ls rt v z,
extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code(code s)f vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var dst v(set_locals(locals s)z))=(Some(panSem.Return out),t).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn [evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc [ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[res|]z]eqn:R;[destruct res|];try discriminate Run.
- destruct(negb _);[discriminate Run|];destruct(is_valid_value _ _ _ _);[|discriminate Run].
exists vs,pc,ls,rt,v,z;auto.
- destruct(bool_decide _);[destruct(FLOOKUP _ _)|];try discriminate Run.
destruct(_ && _)%bool;[|discriminate Run].
lazymatch type of Run with context[evaluate(releasing_handler _ _ _ _,?entry)]=>set(handler:=entry)in * end.
destruct(evaluate(releasing_handler _ _ _ _,handler))as[[r|]u]eqn:H;[injection Run as -> ->|].
all:exfalso;eapply releasing_handler_exit;[exact H|exact Logic.I].
Qed.

Local Lemma witness_database_same_frame {F}(s t:state 64 F) hp db arr n lo hi:
heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->w2n arr+16*n<=w2n hp ->
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
owned_witness_database s db arr n lo hi ->owned_witness_database t db arr n lo hi.
Proof.
intros Hp Limit Fits Mem G D B Db.
apply(owned_witness_database_keeps s t db arr n lo hi hp Db Hp).
- exists hp;split;[rewrite G;exact Hp|split;[reflexivity|exact Limit]].
- exact D.
- exact B.
- intros;rewrite Mem;reflexivity.
- exact(descriptor_rows_stay s t arr hp n lo hi Fits
(proj2(owned_witness_database_lookup s db arr n lo hi Db))
(fun a _ _=>f_equal(fun m=>m a)Mem)).
Qed.
End Qz1272.

Module Qz1273.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz17 Qz5f Qz4b Qz63 Qz46 Qzaa Qzad Qz368 Qzb0 Qza8 Qzac Qza1 Qz64 Qz9a Qzc3b Qz65 Qz366 Qz87a Qza0 Qzc3c.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma length_field_write {F}(s t:state 64 F) q writes len program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64) writes ->
(forall old,offset_value writes 56 old=panSem.Word len) ->
store_trace s q(built_record q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(store_trace_sound s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,read_written_offset;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma descriptor_field_write {F}(s t:state 64 F) q writes arr program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64) writes ->
(forall old,offset_value writes 24 old=panSem.Word arr) ->
store_trace s q(built_record q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros Fits Arr Trace Run.
destruct(store_trace_sound s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,read_written_offset;[apply Arr|vm_compute;reflexivity|exact Fits].
Qed.

Local Lemma scratch_branch_descriptor_len {F}(s t:state 64 F) hp fp sp br arr ptr len out:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "br")br ->has_word s(strlit "arr")arr ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\
memory t(q+n2w 16)%w=panSem.Word br /\memory t(q+n2w 24)%w=panSem.Word arr /\memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros C Ptr O Br Arr P N Run.
assert(Ready:forall (z u:state 64 F) q,
let entry:=set_var (strlit "rec2")(ValWord q)(set_locals(locals s)z) in
w2n q+88<=dimword 64 ->
evaluate(frame_init(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\
(memory u(q+n2w 16)%w=panSem.Word br /\memory u(q+n2w 24)%w=panSem.Word arr /\memory u(q+n2w 56)%w=panSem.Word len) /\
forall a,outside_allocation q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:has_word entry(strlit "rec2")q /\has_word entry(strlit "br")br /\
has_word entry(strlit "arr")arr /\has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as (Q & B & A & Ps & Ns).
destruct(initialized_branch_record entry u q br arr ptr len out Q B A Ps Ns Fit Tail)
as(Val & _ & _ & Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(initialized_branch_pointer entry u q br arr ptr len out Q B A Ps Ns Tail).
- split;[exact(descriptor_field_write entry u q (branch_writes br arr ptr len) arr _ out
ltac:(repeat constructor) ltac:(reflexivity) (branch_trace _ _ _ _ _ _ Q B A Ps Ns) Tail)|].
exact(length_field_write entry u q (branch_writes br arr ptr len) len _ out
ltac:(repeat constructor) ltac:(reflexivity) (branch_trace _ _ _ _ _ _ Q B A Ps Ns) Tail). }
destruct(scratch_record_footprint (strlit "rec2") s t hp fp sp out _ C Ptr O Ready Run)
as(q & u & Val & Mem & Slots & _).
exists q;rewrite Mem;exact(conj Val Slots).
Qed.

Theorem returned_witness_branch_fields_len {F}(s t:state 64 F) hp fp sp arr ptr len lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->w2n arr+272<=w2n hp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
bounded_descriptors s arr 17 lo hi ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\record_descriptor_array t q arr 17 lo hi /\
memory t(q+n2w 16)%w=panSem.Word hp /\
memory t hp=panSem.Word(n2w 3) /\
(forall i,1<=i<22 ->memory t(hp+n2w(8*i))%w=panSem.Word(n2w 0)) /\memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros M Ptr O A Space P N Rows Run.
pose proof(branch_node_heap s t hp fp sp arr ptr len out M Ptr O A P N Run)as Older.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(vs & pc & ls & rt & br & z & u & [= <-] & L & Alloc & Tail & ->).
assert(Lookup:FLOOKUP guest_table(strlit "node_new_branch")=
Some([],(function_body guestFn_node_new_branch,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Lookup in L.
destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Alloc with evaluate(_,?st)=_=>set(input:=st)in * end.
assert(Al:aligned 3 hp) by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(branch_fresh input z hp _ (proj1 M)(proj1 Ptr)(proj1(proj2 O)) Al Alloc)as Fresh.
destruct(new_branch_fields input z hp _ (proj1 M)(proj1 Ptr)(proj1(proj2 O)) Al Alloc)
as(Tag & Zero).
destruct(fresh_node_arenas input z hp fp sp 176 _ Ptr O Fresh)as(Pt & Ot).
destruct Fresh as(-> & Room & _ & _ & _).
match type of Tail with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Keys:has_word entry(strlit "br")hp /\has_word entry(strlit "arr")arr /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len)
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as(B & Arr & Ps & Ns).
assert(Code:code entry=guest_table)
by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)).
destruct(scratch_branch_descriptor_len entry u _ fp sp hp arr ptr len out Code Pt Ot B Arr Ps Ns Tail)
as(q & Val & Node & Desc & Len56).
pose proof(branch_record_heap entry u _ fp sp hp arr ptr len out Code Pt Ot Room B Arr Ps Ns Tail)as Keep.
exists q;split;[exact Val|split;[split|split;[exact Node|split;[|split]]]].
- exact Desc.
- exact(older_heap_keeps_descriptors s u arr 17 hp lo hi Older Space Rows).
- change(memory u hp=panSem.Word(n2w 3));rewrite Keep;[exact Tag|lia].
- intros i Index;change(memory u(hp+n2w(8*i))%w=panSem.Word(n2w 0));rewrite Keep.
+ exact(Zero i ltac:(lia)).
+ rewrite frame_slot_offset by(pose proof(w2n_lt(heap_next hp(n2w 176)));lia);lia.
- exact Len56.
Qed.



Theorem returned_witness_extension_record_len {F}(s t:state 64 F) hp fp sp arr ptr len path plen flag lo hi out:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->w2n arr+32<=w2n hp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]) ->
bounded_descriptors s arr 2 lo hi ->
evaluate(extension_arm,s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\record_descriptor_array t q arr 2 lo hi /\
memory t(q+n2w 8)%w=panSem.Word(n2w 1) /\memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros C Ptr O Arr Space P N Cn Rows Run.
pose proof(extension_record_heap s t hp fp sp arr ptr len path plen flag out C Ptr O Arr P N Cn Run)as Keep.
apply after_mpt_guard in Run;[|exact C].
assert(Ready:forall (z u:state 64 F) q,
let entry:=set_var (strlit "rec")(ValWord q)(set_locals(locals s)z) in
w2n q+88<=dimword 64 ->
evaluate(frame_init(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\
(memory u(q+n2w 24)%w=panSem.Word arr /\memory u(q+n2w 8)%w=panSem.Word(n2w 1) /\memory u(q+n2w 56)%w=panSem.Word len) /\
forall a,outside_allocation q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:has_word entry(strlit "rec")q /\has_word entry(strlit "arr")arr /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len /\
FLOOKUP(locals entry)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]))
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as (Q & A & Ps & Ns & Word).
destruct(initialized_extension_record entry u q arr ptr len path plen flag out Q A Ps Ns Word Fit Tail)
as(Val & _ & Tag & Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(descriptor_field_write entry u q (extension_writes arr ptr len path plen) arr _ out
ltac:(repeat constructor) ltac:(reflexivity) (extension_trace _ _ _ _ _ _ _ _ Q A Ps Ns Word) Tail).
- split;[exact Tag|].
exact(length_field_write entry u q (extension_writes arr ptr len path plen) len _ out
ltac:(repeat constructor) ltac:(reflexivity) (extension_trace _ _ _ _ _ _ _ _ Q A Ps Ns Word) Tail). }
destruct(scratch_record_footprint (strlit "rec") s t hp fp sp out _ C Ptr O Ready Run)
as(q & u & Val & Mem & (Field & Tag & Len56) & _).
exists q;split;[exact Val|split;[split|rewrite Mem;exact(conj Tag Len56)]].
- rewrite Mem;exact Field.
- exact(older_heap_keeps_descriptors s t arr 2 hp lo hi Keep Space Rows).
Qed.
End Qz1273.

Module Qz1274.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb81 Qzb6d Qzb61 Qzb6c Qzb58 Qzb7f Qz77 Qz3c8 Qz921 Qz8d4 Qz400 Qz5f Qz162 Qzb42 Qz42a Qz3c Qz3cc Qz3f1 Qz37e Qz61 Qz3f6 Qz3f5.
Import Parameters.
Import Qzb70 Qzb75 Qzb77 Qzb7a Qzb6d Qzb80 Qzb7b Qzb7f Qzb6c Qzb61 Qz921 Qzb58 Qz3c8 Qz37e Qz5f Qz358 Qz3cb Qz8d4 Qz400 Qzb42 Qzb7d Qz3c6 Qz3cc Qz191 Qz61.
Import alignment.
Import Qzb7b Qzb7f Qz620 Qz61f.
Import Qz3f5.
Import Qzb5a Qz3c9.
Import Qzb73 Qzb74 Qzb6f Qzb6d Qz5f Qzb72 Qz4a.
Import Qzb47 Qzb43 Qz40a Qz43b.
Import Qzb76 Qzb6c Qzb42 Qz61.
Import Qzb68 Qzb69 Qzb6a Qzb5e Qz89f Qz623 Qz3ce Qz2a5 ProtectedGlobal.
Import Qzb67 Qz619.
Import Qzb59 Qzb33 Qzb55 Qz8d5 Qz87c Qz895 Qz908 Qz909 Qz90e Qz6be Qz6bc Qz54c.
Import Qz18 Qz358 Qzb7e Qzb79 Qz3cc Qz3c8 Qz37e.
Import Qzb7c Qz2 Qz387.
Import Qz684.
Import Qzb7d Qz3c Qz305.
Import Qzb78 Qz77 Qz3cb Qz191 Qz427 Qz40c Qz89a Qz39b Qz3f1 Qz3c5.
Import Qzb5f Qzb61 Qzb5d Qzb6b Qzb58 Qz42a Qz921 Qz8d4 Qz162 Qz400 Qz3f2.
Import Qz869.
Import finite_map alist.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz881 Qz883 Qz62b.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz31c Qz31f.
Import Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz400 Qz39b Qz3fc Qz3fa Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.

Import Qz40d Qz407 Qz427 Qzb42.
Import Qz50e Qz3c8 Qz3f6.
Import Qzb47 Qzb46 Qz61e Qz8c.
Import Qzb5d Qzb5e Qz620 Qz61f Qz921 Qz909.
Import Qzb67 Qzb55 Qzb33 Qzb59 Qz8d4 Qz39b Qz42a Qz619 Qz400 Qz3f2 Qz162.
Import panSem.
Import asm.
Import Qzc21 Qzb78 Qz346 Qz684 Qz2f9.
Import Qzb58 Qz42a Qz61f Qz3f3 Qz921 Qz162 Qz5f Qz400 Qz427 Qz3f7 Qz425 Qz89f.
Import Qzb82 Qzb81 Qzb80 Qzb7b Qzb74 Qzb75 Qzb76 Qzb77 Qzb6b Qzb69 Qzb5a Qzb7f Qzb7d Qzb7c Qzb7e Qzb79 Qzb6c Qzb47 Qzb5d Qzb46 Qzb5f Qzb6a Qz102b Qzb61 Qz1033 Qzc3f Qzc3e.
Import Qzb33 Qz8d4 Qz39b Qz40c.
Import Qz3 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d.
Import Qz15d Qz4b Qz63 Qz5 Qz64 Qz15c.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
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
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3e Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz3f1 Qz9a Qz3f4 Qz3f6 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz426 Qz423.
Import Qz412 Qz41a Qz422 Qz3bd.
Import Qz40c Qz61a Qz61d Qz402 Qz407 Qz408 Qz40d.
Import Qz61e Qz620 Qz61f Qz40a Qz357 Qz356.
Import Qz4a Qz71 Qz3ce Qz3c9 Qz3f5 Qz358 Qz94 Qz77 Qz2f9.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qzb59 Qz619.
Import Qzb55 Qzb33 Qz8d4 Qz39b Qz42a Qz624 Qzb46 Qz622 Qz3fa Qz400 Qz3f2 Qz162 Qz909.
Import Base.
Import Qz346 Qz29f Qz46b Qzc00.
Import Qzb59 Qz623 Qz8d5 Qzb67 Qzb5e.
Import Qz1034 Qz1035 Qz872 Qz5e1 Qzb55 Qzb56 Qzb57 Qz3dd Qz328.
Import Qzc35 Qz97 Qza1 Qzc36 Qz50f Qz8cf.
Import Qzc3a Qz369 Qzad Qza6 Qzaa.
Import Qzb3 Qz360 Qzb2 Qz64 Qzb1 Qzb0 Qz36a Qzaf Qzac Qz7f Qz65 Qzc3b Qz4c Qz4d.
Import Qzc49 Qzc4b Qzc47 Qzc15 Qzc03 Qz5 Qz195 Qz50 Qz6c Qz8c.
Import Qzc51 Qzc54 Qzc59 Qz9f Qz63.
Import Qzc4f Qz62 Qz88 Qz3e Qz159 Qz366 Qz60.
Import Qz5d Qz131 Qzb9 Qz5c Qz5e Qz61 Qzc50 Qzc3d Qz18 Qz1b Qz3c Qz71 Qzae Qz49.
Import Qz36b Qzc33 Qza2 Qz39b Qz8db Qz427 Qz40c Qzc01 Qzc34 Qzb33.
Import Qzc42 Qz9ae Qzc5f Qzc41 Qz9a9 Qz9ac Qz9ad Qzc14 Qz5f Qz4b Qz3 Qz1 Qz17 Qz8d4 Qz2f5 Qzc63.

Import Qzc61 Qzc40 Qz89a Qzc3e Qz40a Qz162 Qz46.
Import Qzc37 Qzc45 Qzc46 Qzc4c Qzc5a Qzc5b Qzc5c Qzc3f Qzc64 Qzc60 Qzc62 Qz1037.
Import Qz1248 Qz1273 Qzc3c.
Open Scope N_scope.
Local Opaque evaluate.
(* What a decode step produced: a fresh (or null) node result, or a record carrying its encoding length at +56 and,
   for a branch record, a branch node allocated above the old heap pointer. *)
Definition step_new {F}(t:state 64 F)(hp:word 64)(out:panSem.v 64)(size:word 64):Prop:=
(forall node,out=panSem.RStruct[ValWord(n2w 0);ValWord node] ->node=n2w 0 \/w2n hp<=w2n node) /\
(forall q,out=built_record q ->memory t(q+n2w 56)%w=panSem.Word size /\
(memory t(q+n2w 8)%w=panSem.Word(n2w 2) ->forall br,memory t(q+n2w 16)%w=panSem.Word br ->w2n hp<=w2n br)).
Theorem decoded_step_new {F}(s t:state 64 F)(hp fp sp input size:word 64) lo hi out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->step_new t hp out size.
Proof.
intros M Arena Order P N Low High Upper Run.
destruct(decoded_step_witness_rows_state s t hp fp sp input size lo hi out M Arena Order
P N Low High Upper Run)
as[(Empty & End)|(count & entry & final & Map & Pointers & ArenaOrder & Size & Arr & Rows & Pe & Ne & Mem & G & Case)].
{ split;[intros node E;rewrite Empty in E;injection E as <-;now left|intros q E;rewrite Empty in E;unfold built_record in E;discriminate E]. }
destruct Case as[(-> & Pair)|(-> & Branch)].
- change(w2n(n2w 2:word 64))with 2 in Pointers,ArenaOrder,Size,Rows.
set(list_end:=heap_next hp(n2w 32))in *.
destruct(pair_prefix_old_heap entry final list_end fp sp hp input size out Map Pointers ArenaOrder Arr Pe Ne Pair)
as(arm & end_arm & base & path & plen & flag & MappedArm & PtrArm & OrderArm & GrowArm &
OldCells & A & Ps & Ns & Compact & GArm & MArm & Arm).
change(w2n hp+32<=w2n list_end)in Size.
assert(Available:w2n hp+32<=w2n base)by lia.
pose proof(older_heap_keeps_descriptors entry arm hp 2 list_end lo hi OldCells Size Rows)as Descs.
destruct(pair_arms arm end_arm out Arm)as[Leaf|Extension].
+ destruct(decoded_leaf_cache arm end_arm base fp sp hp path plen flag input size lo hi out
MappedArm PtrArm OrderArm A Descs ltac:(pose proof(w2n_lt hp);lia) Compact Ps Ns Leaf)
as(ptr & len & Answer & _).
split;[intros node E;rewrite Answer in E;injection E as <-;right;lia|intros q E;rewrite Answer in E;unfold built_record in E;discriminate E].
+ destruct(returned_witness_extension_record_len arm end_arm base fp sp hp input size path plen
(ValWord flag)lo hi out(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)
as(record & Answer & Record & Tag8 & Len56).
split;[intros node E;rewrite Answer in E;unfold built_record in E;discriminate E|].
intros q E;rewrite Answer in E;unfold built_record in E;injection E as <-.
split;[rewrite Mem,MArm;exact Len56|].
intros T8;rewrite Mem,MArm,Tag8 in T8;injection T8 as T8;discriminate T8.
- change(w2n(n2w 17:word 64))with 17 in Pointers,ArenaOrder,Size,Rows.
set(base:=heap_next hp(n2w 272))in *.
change(w2n hp+272<=w2n base)in Size.
destruct(returned_witness_branch_fields_len entry final base fp sp hp input size lo hi out
Map Pointers ArenaOrder Arr Size Pe Ne Rows Branch)as(record & Answer & Record & Link & Tag & Zeros & Len56).
split;[intros node E;rewrite Answer in E;unfold built_record in E;discriminate E|].
intros q E;rewrite Answer in E;unfold built_record in E;injection E as <-.
split;[rewrite Mem;exact Len56|].
intros _ br B;rewrite Mem,Link in B;injection B as <-;lia.
Qed.
End Qz1274.

Module Qz1275.
Import Base.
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
Import Qzc45 Qzb3 Qz360 Qzb2 Qz64 Qzae Qzb1 Qzb0 Qz5c Qzc3d Qzc3c Qzb9 Qz61 Qz5e Qz62 Qz5f Qz4b Qz36a Qzaf Qzac Qzc3f Qzc34 Qzc01 Qz39b Qz8d4 Qz89a Qzc14 Qzc15 Qz162 Qz46 Qz3 Qz17 Qz5 Qz1 Qz3c Qz1b Qz7f Qz366 Qz65 Qzc3b Qz159 Qz4c Qz4d Qz60 Qzc3e.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1248 Qz1274 Qz125d Qz909.
Local Lemma decode_arm_shape:
decode_arm=DecCall(strlit "d") (Comb [One;One]) (strlit "_decode_step")
[Var Local(strlit "db");Var Local(strlit "cur_p");Var Local(strlit "cur_n")] decode_tail.
Proof. reflexivity. Qed.
Local Lemma decoder_step_lookup:
FLOOKUP guest_table(strlit "_decode_step")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(function_body guestFn__decode_step,Comb [One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma step_same_frame (m:word_heap) q f g:
frame_fields m q f ->frame_fields m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn [frame_fields];try reflexivity.
- intros A (_ & B & _);rewrite A in B;discriminate B.
- intros (_ & A & _) B;rewrite A in B;discriminate B.
- intros (I & _ & A) (J & _ & B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by
(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.
Local Lemma install_preserves_word {F}(s t:state 64 F) q top frame name w:
name<>top_key ->name<>strlit "slot" ->name<>empty_mode ->
FLOOKUP(locals s)(strlit "d")=Some(built_record q) ->
frame_fields(memory s)q frame ->w2n q+88<=dimword 64 ->
has_word s top_key top ->has_word s name w ->
evaluate(install_witness,s)=(None,t) ->has_word t name w.
Proof.
intros Top Slot Mode D Fields Fit T0 W Run.
destruct(seq_done _ _ _ _ Run)as(u & Link & More).
destruct(seq_done _ _ _ _ More)as(v & PutTop & More').
destruct(seq_done _ _ _ _ More')as(z & Select & PutMode).
destruct(store_keeps_bindings _ _ _ _ Link)as(L & _).
destruct(assignment_state _ _ _ _ PutTop)as(value & Value & ->).
cbn [eval] in Value;rewrite L,D in Value;injection Value as <-.
set(entry:=set_var top_key(ValWord q)u)in *.
assert(T:has_word entry top_key q)by apply bind_same.
assert(M:forall a,a<>q ->memory entry a=memory s a).
{ intros a Other.
unfold entry;cbn [set_var set_locals memory].
assert(Addr:eval s (Op Add [pushed_pointer;Const(n2w 0)])=Some(ValWord q)).
{ cbn [pushed_pointer eval extra.OPT_MMAP];rewrite D.
change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(stored_word s u _ (Var Local top_key) q top Addr T0 Link))a Other). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
assert(Fields':frame_fields(memory entry)q frame).
{ destruct frame;cbn [frame_fields]in *;rewrite ?M by(apply Away;lia);exact Fields. }
rewrite(select_slot entry z q frame T Fields' Select)in PutMode.
destruct(assignment_state _ _ _ _ PutMode)as(value & _ & ->).
apply(bind_other _ empty_mode value name w ltac:(congruence)).
apply(bind_other _ (strlit "slot") (ValWord(first_slot frame)) name w ltac:(congruence)).
unfold entry;apply(bind_other _ top_key (ValWord q) name w ltac:(congruence)).
unfold has_word in *;rewrite L;exact W.
Qed.


(* What a decode iteration leaves: a mode-0 result that is null or allocated at/above the old heap pointer, or a new
   top record whose +56 holds the decoded slice length and whose branch node (if a branch record) is fresh. *)
Theorem decode_iteration_new {F}(s t:state 64 F)
(hp fp sp db top input size:word 64) lo hi frames:
witness_configuration s hp fp sp top frames 1 ->
has_word s(strlit "db")db ->
has_word s(strlit "cur_p")input ->has_word s(strlit "cur_n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(snd witness_loop,s)=(None,t) ->
(forall child,has_word t empty_mode(n2w 0) ->has_word t(strlit "result")child ->child=n2w 0 \/w2n hp<=w2n child) /\
(forall q,has_word t top_key q ->has_word t empty_mode(n2w 2) ->memory t(q+n2w 56)%w=panSem.Word size /\
(memory t(q+n2w 8)%w=panSem.Word(n2w 2) ->forall br,memory t(q+n2w 16)%w=panSem.Word br ->w2n hp<=w2n br)).
Proof.
intros (M & Ptrs & Order & Top & Mode & Chain & Owners & _) Db Input SizeArg Low High Cap Whole.
pose proof Whole as Run.
rewrite(enter_decode s Mode),decode_arm_shape in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & u & Args & L & Call & Tail & Exit).
rewrite(proj1 M)in L.
destruct(decode_step_call _ _ _ _ (dec_clock s) z hp fp sp top frames val L M Ptrs Order Chain Owners Call)
as(next & Grow & Post).
cbn [extra.OPT_MMAP eval]in Args;rewrite Db,Input,SizeArg in Args;injection Args as <-.
unfold lookup_code in L;rewrite decoder_step_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _ (dec_clock s))in Call.
assert(P:has_word callee(strlit "p")input).
{ change(FLOOKUP (FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "p")=Some(ValWord input)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(N:has_word callee(strlit "n")size).
{ change(FLOOKUP (FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "n")=Some(ValWord size)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(decoded_step_new callee z hp fp sp input size lo hi val M Ptrs Order P N Low High Cap Call)as(NewNode & NewRec).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in *.
assert(D:FLOOKUP(locals entry)(strlit "d")=Some val)
by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Leave:forall k w,k<>strlit "d" ->has_word u k w ->has_word t k w).
{ intros k w Diff W;rewrite Exit;apply leave_word;[congruence|exact W]. }
assert(Mode0:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->
has_word t empty_mode(n2w 0) /\has_word t(strlit "result")child).
{ intros child Answer;rewrite Answer in D;pose proof(child_decode_tail entry u child D Tail)as U.
split;apply Leave;try discriminate;rewrite U.
- apply bind_same.
- apply(bind_other _ empty_mode (ValWord(n2w 0)) (strlit "result") child ltac:(discriminate));apply bind_same. }
assert(NotTwo:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->~has_word t empty_mode(n2w 2)).
{ intros child Answer T2;destruct(Mode0 child Answer)as(T0 & _);unfold has_word in T0,T2;rewrite T0 in T2;
injection T2 as T2;discriminate T2. }
assert(Child:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->forall c,has_word t(strlit "result")c ->c=child).
{ intros child Answer c R;destruct(Mode0 child Answer)as(_ & Rc);unfold has_word in R,Rc;rewrite Rc in R;injection R as ->;reflexivity. }
destruct Post as[(V & _)|[(child & V & _)|(f & (q & V & NZ & Floor & Room & Arena & Ord & PhysicalFields & Ch) & _)]].
- split;[intros c _ R;left;exact(Child(n2w 0)V c R)|intros q _ T2;exfalso;exact(NotTwo _ V T2)].
- split;[intros c _ R;rewrite(Child child V c R);exact(NewNode child V)|intros q _ T2;exfalso;exact(NotTwo _ V T2)].
- rewrite V in D.
pose proof(record_decode_tail entry u q D Tail)as Install.
assert(T:has_word entry top_key top)
by(unfold entry;apply bind_other;[discriminate|exact Top]).
destruct(install_write_address entry u (ValWord(n2w 1)) q top D T Install)as(Link & Kept).
assert(Mode0':~has_word t empty_mode(n2w 0)).
{ assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_ & _ & _ & _ & B & _);exact B).
destruct(install_witness_state entry u (ValWord(n2w 1)) q top (w2n fp)(w2n sp)scratchEnd
frames f D T NZ Floor Room Lim ltac:(vm_compute;discriminate) PhysicalFields Ch Install)
as(_ & _ & Mode' & _).
intro T0;pose proof(Leave empty_mode(n2w 2)ltac:(discriminate)Mode')as T2.
unfold has_word in T0,T2;rewrite T0 in T2;injection T2 as T2;discriminate T2. }
assert(TopQ:has_word t top_key q).
{ assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_ & _ & _ & _ & B & _);exact B).
destruct(install_witness_state entry u (ValWord(n2w 1)) q top (w2n fp)(w2n sp)scratchEnd
frames f D T NZ Floor Room Lim ltac:(vm_compute;discriminate) PhysicalFields Ch Install)
as(_ & Top' & _).
exact(Leave top_key q ltac:(discriminate) Top'). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;pose proof(w2n_lt sp);apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
split;[intros c T0;exfalso;exact(Mode0' T0)|].
intros q' Tq _;assert(q'=q)as ->by(unfold has_word in Tq,TopQ;rewrite TopQ in Tq;injection Tq as ->;reflexivity).
destruct(NewRec q V)as(L56 & B16).
assert(Mt:forall a,a<>q ->memory t a=memory z a)by(intros a A;rewrite Exit;exact(Kept a A)).
split;[rewrite Mt by(apply Away;lia);exact L56|].
intros T8 br B;rewrite Mt in T8,B by(apply Away;lia);exact(B16 T8 br B).
Qed.
End Qz1275.

Module Qz1276.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz63 Qz4b Qz7f Qz5 Qz3 Qz1 Qz159 Qz1b Qz46 Qz195 Qz4d Qz4c Qz60.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Definition hash_store (off:N)e:prog 64:=Store(increment(strlit "nd")(n2w off))e.

Local Lemma cache_after_hash_fields {F}(s t:state 64 F) base digest ret:
has_word s(strlit "nd")base ->has_word s(strlit "hash")digest ->
w2n base+32<=dimword 64 ->
evaluate(node_tail guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 0) /\memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros Nd Hash Limit Run.
change(evaluate(Seq(hash_store 0(Const(n2w 0)))(Seq(hash_store 8(Const(n2w 0)))
(Seq(hash_store 16(Const(n2w 0)))(Seq(hash_store 24(loc "hash"))(panLang.Return(loc "nd"))))),s)=
(Some(panSem.Return ret),t))in Run.
destruct(return_after_store _ _ _ _ _ _ Run)as(u & Put & R1).
destruct(return_after_store _ _ _ _ _ _ R1)as(v & Put8 & R2).
destruct(return_after_store _ _ _ _ _ _ R2)as(w & Put16 & R3).
destruct(return_after_store _ _ _ _ _ _ R3)as(z & Put24 & Exit).
pose proof(increment_eval _ _ _ (n2w 0) Nd)as Address;rewrite(proj1 WORD_ADD_0)in Address.
destruct(stored_word s u _ (Const(n2w 0)) _ (n2w 0) Address eq_refl Put)as(_ & Tag & _).
destruct(store_keeps_bindings _ _ _ _ Put)as(Lu & _).
destruct(store_keeps_bindings _ _ _ _ Put8)as(Lv & _).
destruct(store_keeps_bindings _ _ _ _ Put16)as(Lw & _).
assert(U:has_word u(strlit "nd")base)by(unfold has_word;rewrite Lu;exact Nd).
assert(V:has_word v(strlit "nd")base)by(unfold has_word;rewrite Lv,Lu;exact Nd).
assert(W:has_word w(strlit "nd")base)by(unfold has_word;rewrite Lw,Lv,Lu;exact Nd).
assert(D:eval w(loc "hash")=Some(ValWord digest))by(cbn [loc eval];rewrite Lw,Lv,Lu;exact Hash).
destruct(stored_word u v _ (Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ (n2w 8)U)eq_refl Put8)as(_ & _ & Keep8).
destruct(stored_word v w _ (Const(n2w 0)) _ (n2w 0) (increment_eval _ _ _ (n2w 16)V)eq_refl Put16)as(_ & S16 & Keep16).
destruct(stored_word w z _ _ _ _ (increment_eval _ _ _ (n2w 24)W)D Put24)as(_ & _ & Keep24).
rewrite evaluate_eqn in Exit;cbn [evaluate_body]in Exit.
destruct(eval z _)in Exit;[destruct(_<=?_)in Exit|];try discriminate Exit.
injection Exit as _ <-;split;[change(memory z base=panSem.Word(n2w 0))|change(memory z(base+n2w 16)%w=panSem.Word(n2w 0))].
- rewrite Keep24,Keep16,Keep8;[exact Tag| | |];
intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia.
- rewrite Keep24;[exact S16|];intro Eq;apply(f_equal w2n)in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.

Theorem returned_hashed_constructor_cache {F}(s t:state 64 F) base digest ret:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n heap_limit ->has_word s(strlit "hash")digest ->
evaluate(function_body guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 0) /\memory t(base+n2w 16)%w=panSem.Word(n2w 0).
Proof.
intros C Heap Top Hash Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)
as(args & pc & ls & rt & val & u & final & [= <-] & Look & Call & Tail & ->).
unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(heap_alloc_return st u (n2w 32)val C
eq_refl Call)as(addr & Hp & Room & High & -> & _ & _)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord addr))in Hp.
rewrite Heap in Hp;injection Hp as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st) in * end.
change(memory final base=panSem.Word(n2w 0) /\memory final(base+n2w 16)%w=panSem.Word(n2w 0)).
apply(cache_after_hash_fields entry final base digest ret).
- apply bind_same.
- apply bind_other;[discriminate|exact Hash].
- specialize(Room Top);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt heap_limit);lia.
- exact Tail.
Qed.
End Qz1276.

Module Qz1277.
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
Import Qz366 Qza2 Qzc32 Qz1276.
Definition resolved_hash_cache {F}(s:state 64 F) (v:panSem.v 64):Prop:=forall ptr,
v=panSem.RStruct[ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] ->
ptr<>n2w 0 ->memory s ptr=panSem.Word(n2w 0) /\memory s(ptr+n2w 16)%w=panSem.Word(n2w 0).

Theorem resolve_step_cache {F} (s t:state 64 F) hp fp sp out :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->
resolved_hash_cache t out.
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
intros ptr H _;discriminate H. }
apply return_path_split in Bytes;[|reflexivity];destruct Bytes as [Empty|Lookup].
{ destruct (return_four _ _ _ _ _ _ _ Empty) as (w & x & sz & h & [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
intros ptr H Nonzero;injection H as <-;contradiction. }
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
intros ptr Eq _;discriminate Eq. }
destruct (returned_bind_state _ _ _ _ _ _ _ _ Miss) as (argsH & pcH & lsH & rtH & node & alloc & final & Hargs & LH & Alloc & Ret & ->).
cbn [extra.OPT_MMAP eval] in Hargs;rewrite IF in Hargs;injection Hargs as <-.
destruct PostDB as (Map & _ & P & Low & High).
assert (Code:code found=guest_table) by exact (proj1 Map);rewrite Code in LH.
pose proof (hashed_call_fresh hash pcH lsH rtH (dec_clock found) alloc hp fp sp node LH Code P O Alloc) as Fresh.
assert(Tag:memory alloc hp=panSem.Word(n2w 0) /\memory alloc(hp+n2w 16)%w=panSem.Word(n2w 0)).
{ assert(Fn:FLOOKUP guest_table(strlit "node_new_hashed")=Some
([(strlit "hash",One)],(function_body guestFn_node_new_hashed,One)))by(vm_compute;reflexivity).
pose proof LH as Look;unfold lookup_code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>exact(returned_hashed_constructor_cache st alloc hp hash node
Code (proj1 P) (proj1(proj2 O)) eq_refl Alloc)end. }
destruct Fresh as (-> & Room & Limit & _ & Outside).
destruct (return_four _ _ _ _ _ _ _ Ret) as (w & x & sz & h & [= <-] & X & [= <-] & [= <-] & -> & ->).
cbn [eval set_var set_locals locals] in X;rewrite FLOOKUP_UPDATE in X;injection X as <-.
intros ptr Eq _;injection Eq as EqP;subst ptr;exact Tag.
Qed.
End Qz1277.

Module Qz1278.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qzc49 Qzc4b Qzc47 Qzc3f Qz36b Qza2 Qzae Qz88 Qzc3d Qzc3c Qzc14 Qzc15 Qzc03 Qz61 Qz5e Qz5c Qz5f Qz4b Qz162 Qz17 Qz39b Qzc01 Qz8d4 Qz89a Qzc34 Qz5 Qz3 Qz1 Qz159 Qz1b Qz46 Qz195 Qz3c Qz50 Qz6c Qz8c Qz366 Qzc3e Qz3e.

Import Qz1262 Qz90e Qz908.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Base.
Import words.
Import lemmas.
Import panSem.
Import Ast.
Import Qz36b Qzc33 Qza2 Qz5f Qz4b Qz17 Qz39b Qz8d4 Qz8db Qz427 Qz40c Qzc01 Qzc34 Qzb33 Qz46 Qz89a Qz3 Qzc3e.
Import Ast.
Import Qzc3f.
Import Qzb55 Qz328 Qz1248 Qz1277 Qzc4c Qz1035 Qz125d Qz909 Qz87c Qz6be Qz6bc Qz54c.
Theorem resolved_child_extras {F}(s t:state 64 F)
(hp fp sp child:word 64) lo hi kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
trie_blocks(w2n hp)live kinds ->holds(trie_graph_assertion kinds live)(memory s) ->
holds(witness_value_slices lo hi kinds live)(memory s) ->decoded_extras s live kinds ->
evaluate(function_body guestFn__resolve_step,s)=
(Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord child;ValWord(n2w 0);ValWord(n2w 0)])),t) ->
exists next ks more,arena_pointers t next fp sp /\ordered_arenas next fp sp /\
trie_blocks(w2n next)more ks /\holds(trie_graph_assertion ks more)(memory t) /\
holds(witness_value_slices lo hi ks more)(memory t) /\live_child more child /\
(forall n,live n ->more n /\ks n=kinds n) /\witness_nodes_added_above(w2n hp)live more /\decoded_extras t more ks /\
(forall n,more n ->~live n ->ks n=hashed_block).
Proof.
intros M Arena Order Layout Graph Values Extras Run.
destruct(resolve_step_heap s t hp fp sp _ M Arena Order Run)as(Frame & Child).
pose proof(resolve_step_cache s t hp fp sp _ M Arena Order Run)as TagC.
assert(Tag:forall ptr,_ ->ptr<>n2w 0 ->memory t ptr=panSem.Word(n2w 0))by(intros ptr E N0;exact(proj1(TagC ptr E N0))).
pose proof(decoded_extras_old s t hp live kinds Layout Extras Frame)as OldX.
pose proof Order as(HBase & HCap & _ & _ & _ & HAl & _).
destruct(resolve_step_post s t hp fp sp _ M Arena Order Run)
as(next & Grow & NextOrder & NextArena & _ & Result).
destruct(decide(child=n2w 0))as[->|Nonzero].
- exists next,kinds,live;split;[exact NextArena|split;[exact NextOrder|]].
split.
+ destruct Layout as(A & B);split;[intros n In;specialize(A n In);lia|exact B].
+ exact(conj(preserve_older_witness_graph _ _ hp _ _ Layout Graph Frame)
(conj(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values Frame)
(conj(or_introl eq_refl)(conj (fun n In=>conj In eq_refl)(conj(fun n In=>or_introl In)(conj OldX(fun n Mn Nn=>False_rect _(Nn Mn)))))))).
- destruct(Child child eq_refl)as[Bad| ->];[contradiction|].
assert(Room:w2n hp+32<=w2n next).
{ destruct Result as[(p & E & Fit)|(p & bytes & hash & E)];[injection E as <-;exact Fit|discriminate E]. }
destruct(publish_hashed_witness_node (memory s)(memory t)hp(w2n next)lo hi kinds live Layout Room
Graph Values Frame (Tag hp eq_refl Nonzero))as(Blocks & Structure & Payload).
exists next,(extended_kind kinds hp hashed_block),(fun n=>live n \/n=hp).
split;[exact NextArena|split;[exact NextOrder|split;[exact Blocks|split;[exact Structure|split;[exact Payload|]]]]].
split;[right;right;reflexivity|split].
+ intros n In;split;[now left|].
unfold extended_kind;destruct(decide _)as[->|_];[|reflexivity].
destruct Layout as(Fit & _);specialize(Fit hp In);destruct(kinds hp);cbn [trie_block_bytes]in Fit;lia.
+ split;[intros q [In| ->];[now left|right;lia]|].
pose proof NextOrder as(_ & NHi & _).
split.
2:{ intros n [I| ->] NI;[contradiction|unfold extended_kind;destruct(decide(hp=hp));congruence]. }
apply(decoded_extras_extend t live kinds hp hashed_block OldX).
* intro In;destruct Layout as(Fit & _);specialize(Fit hp In);pose proof(trie_minimum_block(kinds hp));lia.
* exact HAl.
* apply fresh_cache_domain;[exact HBase|lia|exact HAl].
* rewrite(proj2(TagC hp eq_refl Nonzero));cbn[theWord];change heapEnd with 33806089704;cbn;lia.
* exact Logic.I.
Qed.


Theorem resolve_iteration_new {F}(s t:state 64 F)
(hp fp sp db originals top:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
witness_forest s hp lo hi kinds live ->
has_word s top_key top ->has_word s empty_mode(n2w 2) ->has_word s(strlit "db")db ->
has_word s(strlit "slot")(n2w(witness_frame_item frame)) ->
evaluate(snd witness_loop,s)=(None,t) ->
(forall a,w2n sp<=w2n a ->a<>(top+n2w 80)%w ->memory t a=memory s a) /\
(forall child,has_word t empty_mode(n2w 0) ->has_word t(strlit "result")child ->child=n2w 0 \/w2n hp<=w2n child).
Proof.
intros M Arena Order Db DbSize Chain Records Separated Forest Top Mode DbLocal Slot Run.
pose proof Run as Whole.
rewrite(enter_resolution s Mode)in Run.
assert(HpRange:w2n hp<=w2n heap_limit)by exact(proj1(proj2 Order)).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
pose proof Records as(rec_array & prev & _ & Descriptor & _ & _ & _).
assert(Small:witness_frame_item frame<witness_record_rows frame).
{ destruct frame as[|slot];[cbn;lia|].
destruct Chain as(_ & _ & _ & (Fits & _) & _);cbn;lia. }
destruct(resolved_witness_slot_bounds s t hp fp sp db originals top rec_array n
(witness_record_rows frame)(witness_frame_item frame)lo hi M Arena Order HpRange DbSize Db
Descriptor Small Top Slot DbLocal Run)
as(callee & mid & finish & value & input & size & Layout & DbC & Exit & InL & InH &
P & N & Call & Tail & Bounds).
set(before:=set_var(strlit "arr")(ValWord rec_array)s)in *.
set(enter:=set_var(strlit "r")value(set_locals(locals before)mid))in *.
assert(Code:code callee=guest_table)by exact(eq_trans(f_equal (@code _ _)Layout)(proj1 M)).
assert(Map:mapped callee)by exact(conj Code(eq_trans(f_equal (@memaddrs _ _)Layout)(proj2 M))).
assert(Mem:memory callee=memory s)by exact(f_equal (@memory _ _)Layout).
assert(G:globals callee=globals s)by exact(f_equal (@globals _ _)Layout).
assert(Ptrs:arena_pointers callee hp fp sp)by(unfold arena_pointers;rewrite G;exact Arena).
destruct(resolve_step_post callee mid hp fp sp value Map Ptrs Order Call)
as(next & Grow & NextOrder & Next & High & Choice).
assert(T:has_word enter top_key top)
by(unfold has_word,enter,before,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top).
assert(R:FLOOKUP(locals enter)(strlit "r")=Some value)
by(unfold enter;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(ChainM:witness_chain(memory enter)(w2n sp)scratchEnd top(frame::rest)).
{ apply(witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Above _];change(memory mid a=memory s a);rewrite <-Mem;apply High;exact Above. }
assert(KeepMeta:forall a,a<>(top+n2w 80)%w ->memory finish a=memory mid a).
{ exact(resolve_tail_footprint enter finish top value next T R Choice Tail). }
assert(TopAddr:w2n(top+n2w 80)%w=w2n top+80).
{ destruct Chain as(_ & Low & End & _);apply frame_slot_offset;lia. }
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory finish a=memory mid a).
{ intros a Below;apply KeepMeta;intros ->;rewrite TopAddr in Below.
destruct Chain as(_ & Low & _);destruct NextOrder as(_ & A & B & C & _);lia. }
destruct(resolve_step_heap callee mid hp fp sp value Map Ptrs Order Call)as(Old & At).
assert(Final:forall key w,key<>strlit "r" ->key<>strlit "arr" ->
has_word finish key w ->has_word t key w).
{ intros key w Diff Arr W;rewrite Exit;apply leave_word;[congruence|apply leave_word;[congruence|exact W]]. }
split.
{ intros a A N80;rewrite Exit;change(memory finish a=memory s a);rewrite KeepMeta by exact N80;rewrite <-Mem;apply High;exact A. }
intros c T0 Rc.
destruct Choice as[(child & Result & ChildBound)|(p0 & n0 & hash & Result)].
- rewrite Result in R.
destruct(resolved_witness_state false enter finish top child (n2w 0)(n2w 0)
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(_ & _ & Child & _).
pose proof(Final(strlit "result")child ltac:(discriminate) ltac:(discriminate) Child)as Ct.
unfold has_word in Rc,Ct;rewrite Ct in Rc;injection Rc as <-.
destruct(At child Result)as[->| ->];[now left|right;lia].
- rewrite Result in Call.
destruct(resolved_reference_payload_words callee mid input size p0 n0 hash Code P N Call)
as(ptr & len & -> & ->).
rewrite Result in R.
destruct(resolved_witness_state true enter finish top ptr len hash
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)as(_ & Md & _).
pose proof(Final empty_mode _ ltac:(discriminate) ltac:(discriminate) Md)as Mt.
unfold has_word in T0,Mt;rewrite Mt in T0;injection T0 as T0;discriminate T0.
Qed.

Theorem resolve_iteration_paths {F}(s t:state 64 F)
(hp fp sp db originals top:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
witness_forest s hp lo hi kinds live ->decoded_extras s live kinds ->separated_graph_paths s(w2n hp)live kinds ->
has_word s top_key top ->has_word s empty_mode(n2w 2) ->has_word s(strlit "db")db ->
has_word s(strlit "slot")(n2w(witness_frame_item frame)) ->
evaluate(snd witness_loop,s)=(None,t) ->
exists next ks more descends,w2n hp<=w2n next /\
arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key top /\has_word t empty_mode(n2w(resolve_mode descends)) /\
witness_chain(memory t)(w2n sp)scratchEnd top(frame::rest) /\
active_witness_records t next lo hi ks more top(frame::rest) /\
separated_record_arrays (memory t) top(frame::rest) ks more /\
owned_witness_database t db originals n lo hi /\
witness_forest t next lo hi ks more /\witness_next_payload t lo hi more descends /\
witness_nodes_added_above(w2n hp)live more /\old_heap_words s t hp /\(forall n0,live n0 ->ks n0=kinds n0) /\
has_word t(strlit "db")db /\(forall v,has_word s go_key v ->has_word t go_key v) /\decoded_extras t more ks /\separated_graph_paths t(w2n next)more ks /\
(forall L,path_cells_above s L live kinds ->path_cells_above t L more ks).
Proof.
intros M Arena Order Db DbSize Chain Records Separated Forest Extras Paths Top Mode DbLocal Slot Run.
pose proof Run as Whole.
rewrite(enter_resolution s Mode)in Run.
assert(HpRange:w2n hp<=w2n heap_limit)by exact(proj1(proj2 Order)).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
pose proof Records as(rec_array & prev & _ & Descriptor & _ & _ & _).
assert(Small:witness_frame_item frame<witness_record_rows frame).
{ destruct frame as[|slot];[cbn;lia|].
destruct Chain as(_ & _ & _ & (Fits & _) & _);cbn;lia. }
destruct(resolved_witness_slot_bounds s t hp fp sp db originals top rec_array n
(witness_record_rows frame)(witness_frame_item frame)lo hi M Arena Order HpRange DbSize Db
Descriptor Small Top Slot DbLocal Run)
as(callee & mid & finish & value & input & size & Layout & DbC & Exit & InL & InH &
P & N & Call & Tail & Bounds).
set(before:=set_var(strlit "arr")(ValWord rec_array)s)in *.
set(enter:=set_var(strlit "r")value(set_locals(locals before)mid))in *.
assert(Code:code callee=guest_table)by exact(eq_trans(f_equal (@code _ _)Layout)(proj1 M)).
assert(Map:mapped callee)by exact(conj Code(eq_trans(f_equal (@memaddrs _ _)Layout)(proj2 M))).
assert(Mem:memory callee=memory s)by exact(f_equal (@memory _ _)Layout).
assert(G:globals callee=globals s)by exact(f_equal (@globals _ _)Layout).
assert(Ptrs:arena_pointers callee hp fp sp)by(unfold arena_pointers;rewrite G;exact Arena).
destruct(resolve_step_post callee mid hp fp sp value Map Ptrs Order Call)
as(next & Grow & NextOrder & Next & High & Choice).
assert(T:has_word enter top_key top)
by(unfold has_word,enter,before,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top).
assert(R:FLOOKUP(locals enter)(strlit "r")=Some value)
by(unfold enter;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(ChainM:witness_chain(memory enter)(w2n sp)scratchEnd top(frame::rest)).
{ apply(witness_chain_protected _ (memory s) _ (w2n sp));try assumption;try lia.
intros a [Above _];change(memory mid a=memory s a);rewrite <-Mem;apply High;exact Above. }
assert(KeepMeta:forall a,a<>(top+n2w 80)%w ->memory finish a=memory mid a).
{ exact(resolve_tail_footprint enter finish top value next T R Choice Tail). }
assert(TopAddr:w2n(top+n2w 80)%w=w2n top+80).
{ destruct Chain as(_ & Low & End & _);apply frame_slot_offset;lia. }
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory finish a=memory mid a).
{ intros a Below;apply KeepMeta;intros ->;rewrite TopAddr in Below.
destruct Chain as(_ & Low & _);destruct NextOrder as(_ & A & B & C & _);lia. }
destruct(resolve_step_heap callee mid hp fp sp value Map Ptrs Order Call)as(Old & _).
assert(Kept:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepNew by lia;rewrite Old by exact Low;rewrite Mem;reflexivity. }
assert(KeptRecords:forall a,active_witness_record_cell(memory s)top(frame::rest)a ->memory t a=memory s a).
{ intros a Seat;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepMeta;[|exact(active_record_observations_avoid_metadata _ _ _ _ _ _ _ _ Chain Ceiling Seat (or_intror(or_intror eq_refl)))].
destruct(active_record_observations_in_scratch top(frame::rest)(memory s)(w2n sp)scratchEnd a Chain Ceiling Seat)
as(Above & _);rewrite <-Mem;apply High;exact Above. }
assert(Incoming:witness_forest callee hp lo hi kinds live)by(unfold witness_forest;rewrite Mem;exact Forest).
destruct Incoming as(Blocks & Graph & Values).
assert(ExC:decoded_extras callee live kinds)by(unfold decoded_extras,witness_edges,slot_at;rewrite Mem;exact Extras).
pose proof Order as(_ & _ & _ & _ & _ & HpAl & _).
destruct(evaluate_invariants _ _ _ _ Call)as(Dc & _ & Bc & _).
assert(PathC:separated_graph_paths callee(w2n hp)live kinds).
{ intros q Q Pb;destruct(Paths q Q Pb)as(key & len & P1 & P2 & Sl & Dj);exists key,len;rewrite Mem.
split;[exact P1|split;[exact P2|split;[|exact Dj]]].
destruct Sl as[Z|(Kf & Pre)];[now left|right;split;[exact Kf|]].
intros q0 Q0;destruct(Pre q0 Q0)as(w & Lw & Sw);exists w;split;[|exact Sw].
unfold loaded_byte,mem_load_byte in *;assert(BL:be callee=be s)by(pose proof(f_equal(@be _ _)Layout)as X;cbn in X;exact X).
rewrite Mem,(proj2 Map),BL,<-(proj2 M);exact Lw. }
assert(Outcome:exists ks more descends,witness_forest mid next lo hi ks more /\decoded_extras mid more ks /\separated_graph_paths mid(w2n next)more ks /\
(forall q,more q ->~live q ->~path_block(ks q)) /\
(forall n0,live n0 ->more n0 /\ks n0=kinds n0) /\witness_nodes_added_above(w2n hp)live more /\
has_word finish top_key top /\has_word finish empty_mode(n2w(resolve_mode descends)) /\
witness_next_payload finish lo hi more descends /\
globals finish=globals mid /\witness_chain(memory finish)(w2n sp)scratchEnd top(frame::rest)).
{ destruct Choice as[(child & Result & ChildBound)|(p0 & n0 & hash & Result)].
- rewrite Result in Call,R.
destruct(resolved_child_extras callee mid hp fp sp child lo hi kinds live
Map Ptrs Order Blocks Graph Values ExC Call)
as(end_heap & ks & more & Ptr & _ & NewBlocks & NewGraph & NewValues & Live & Monotone & Growth & XMid & HashNew).
pose proof(proj1 Ptr)as End;rewrite(proj1 Next)in End;injection End as <-.
destruct(resolved_witness_state false enter finish top child (n2w 0)(n2w 0)
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)
as(FinalTop & Md & Child & Global & Ch & _).
exists ks,more,false;split;[exact(conj NewBlocks(conj NewGraph NewValues))|split;[exact XMid|split;[intros q Q Pb;destruct(classical_dec(live q))as[Lq|Nq];[exact(old_paths_survive callee mid hp next live kinds more ks PathC Blocks HpAl Grow Dc Bc Old Growth(fun n0 H=>proj2(Monotone n0 H))q Lq Pb)|rewrite(HashNew q Q Nq)in Pb;destruct Pb as[E|E];discriminate E]|]]].
split;[intros q Q Nq Pb;rewrite(HashNew q Q Nq)in Pb;destruct Pb as[E|E];discriminate E|].
split;[exact Monotone|split;[exact Growth|]].
split;[exact FinalTop|split;[exact Md|split;[exists child;auto|auto]]].
- rewrite Result in Call.
destruct(resolved_reference_payload_words callee mid input size p0 n0 hash Code P N Call)
as(ptr & len & -> & ->).
destruct(Bounds ptr len hash Result)as(L & H).
rewrite Result in R.
destruct(resolved_witness_state true enter finish top ptr len hash
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)
as(FinalTop & Md & (CurP & CurN) & Global & Ch & _).
exists kinds,live,true;split;[|split;[exact(decoded_extras_old callee mid hp live kinds Blocks ExC Old)|split;[intros q Q Pb;exact(old_paths_survive callee mid hp next live kinds live kinds PathC Blocks HpAl Grow Dc Bc Old(fun n0 H=>or_introl H)(fun n0 H=>eq_refl)q Q Pb)|]]].
+ split.
* destruct Blocks as(Fit & Disjoint);split;[intros q In;specialize(Fit q In);lia|exact Disjoint].
* exact(conj(preserve_older_witness_graph _ _ hp _ _ Blocks Graph Old)
(preserve_older_witness_values _ _ hp lo hi _ _ Blocks Values Old)).
+ split;[intros q Q Nq;contradiction|split;[intros q In;exact(conj In eq_refl)|split;[intros q In;now left|]]].
split;[exact FinalTop|split;[exact Md|split;[exists ptr,len;auto|auto]]]. }
destruct Outcome as(ks & more & descends & (LayoutMid & GraphMid & ValuesMid) & XMid & PathMid & NewNP &
Extends & NewAbove & FinalTop & Md & Payload & Global & Ch).
assert(Final:forall key w,key<>strlit "r" ->key<>strlit "arr" ->
has_word finish key w ->has_word t key w).
{ intros key w Diff Arr W;rewrite Exit;apply leave_word;[congruence|apply leave_word;[congruence|exact W]]. }
assert(NextT:arena_pointers t next fp sp).
{ rewrite Exit;change(arena_pointers finish next fp sp);unfold arena_pointers;rewrite Global;exact Next. }
assert(Owned:owned_witness_database t db originals n lo hi).
{ destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
refine(owned_witness_database_keeps s t db originals n lo hi hp Db (proj1 Arena)
_ Dom Endian _ _).
- exists next;split;[exact(proj1 NextT)|split;[exact Grow|exact(proj1(proj2 NextOrder))]].
- intros a Above Low;exact(Kept a Low).
- apply(descriptor_rows_stay s t originals hp n lo hi DbSize
(proj2(owned_witness_database_lookup s db originals n lo hi Db))).
intros a Above Low;exact(Kept a Low). }
exists next,ks,more,descends;split;[exact Grow|split;[exact NextT|split;[exact NextOrder|]]].
split;[apply Final;[discriminate|discriminate|exact FinalTop]|].
split;[apply Final;[discriminate|discriminate|exact Md]|].
split;[rewrite Exit;exact Ch|].
split;[exact(preserve_active_witness_records s t hp next lo hi kinds live ks more
top(frame::rest)Records Grow Extends Kept KeptRecords)|].
split;[exact(old_record_arrays_stay_separated s t hp lo hi kinds live ks more top(frame::rest)
Records Separated NewAbove (fun j J=>proj2(Extends j J)) KeptRecords)|].
split;[exact Owned|split].
- rewrite Exit;change(witness_forest finish next lo hi ks more);split;[exact LayoutMid|].
exact(conj(preserve_older_witness_graph _ _ next _ _ LayoutMid GraphMid KeepNew)
(preserve_older_witness_values _ _ next lo hi _ _ LayoutMid ValuesMid KeepNew)).
- split;[|split;[exact NewAbove|split;[exact Kept|split;[intros j J;exact(proj2(Extends j J))|split]]]].
2:{ unfold has_word;rewrite(Qz3e.framed_sound (strlit "db") resolve_arm eq_refl s t None Run Logic.I);exact DbLocal. }
2:{ split;[intros v V;unfold has_word;rewrite(Qz3e.framed_sound go_key resolve_arm eq_refl s t None Run Logic.I);exact V|].
split;[apply(decoded_extras_old mid t next more ks LayoutMid XMid);intros a Below;rewrite Exit;exact(KeepNew a Below)|].
pose proof NextOrder as(_ & _ & _ & _ & _ & NAl & _).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dw & _ & Bw & _).
split.
{ intros q Q Pb;apply(old_paths_survive mid t next next more ks more ks PathMid LayoutMid NAl(N.le_refl _));
[rewrite Dw,Dc,(proj2 Map),(proj2 M);reflexivity|rewrite Bw,Bc;pose proof(f_equal(@be _ _)Layout)as X;cbn in X;exact(eq_sym X)|intros a Below;rewrite Exit;exact(KeepNew a Below)|intros n0 H;now left|intros n0 H;reflexivity|exact Q|exact Pb]. }
intros L Ab.
assert(AbC:path_cells_above callee L live kinds)by(unfold path_cells_above;rewrite Mem;exact Ab).
assert(AbM:path_cells_above mid L more ks).
{ intros q Q Pb key len K Lq a A;destruct(classical_dec(live q))as[Lv|Nv].
- exact(old_cells_survive callee mid hp L live kinds ks AbC Blocks Old(fun n0 H=>proj2(Extends n0 H))q Lv Pb key len K Lq a A).
- exfalso;exact(NewNP q Q Nv Pb). }
assert(KeepT:forall a,w2n a+8<=w2n next ->memory t a=memory mid a)by(intros a0 B0;rewrite Exit;exact(KeepNew a0 B0)).
intros q Q Pb key len K Lq a A;exact(old_cells_survive mid t next L more ks ks AbM LayoutMid KeepT(fun n0 _=>eq_refl)q Q Pb key len K Lq a A). }
destruct descends.
+ destruct Payload as(p & n0 & CurP & CurN & L & H).
exists p,n0;split;[apply Final;[discriminate|discriminate|exact CurP]|].
split;[apply Final;[discriminate|discriminate|exact CurN]|auto].
+ destruct Payload as(child & Returned & Live);exists child;split.
* apply Final;[discriminate|discriminate|exact Returned].
* exact Live.
Qed.
End Qz1278.

Module Qz1279.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzc46 Qzc4c Qzc5a Qzc3f Qzc4f Qzc3e Qzc50 Qzc14 Qzc3d Qzb9 Qz131 Qz5d Qz5e Qz61 Qz5c Qz5f Qz4b Qz62 Qz88 Qzae Qz162 Qz8d4 Qz89a Qz1 Qz3e Qz159 Qz17 Qz366 Qz60 Qz1b.

Open Scope N_scope.


Import Qzc5b Qzb9 Qz1258 Qz1261 Qz1275 Qz1278 Qz125e Qz1274 Qz1248 Qzb55 Qzb3 Qz8b Qz360.
Local Opaque evaluate.




Local Lemma witness_database_rows_fit {F}(s:state 64 F) db arr n lo hi end_db:
protected_witness_database s db arr n lo hi end_db ->w2n arr+16*n<=w2n end_db.
Proof. intros(_ & _ & _ & _ & _ & _ & _ & Fit & _);exact Fit. Qed.

Lemma witness_chain_unique m lo lo' hi top fs fs':witness_chain m lo hi top fs ->witness_chain m lo' hi top fs' ->fs=fs'.
Proof.
revert top lo lo' fs';induction fs as[|f rest IH];intros top lo lo' fs' A B;destruct fs' as[|g more].
- reflexivity.
- destruct B as(NZ & _);cbn in A;contradiction.
- destruct A as(NZ & _);cbn in B;contradiction.
- destruct A as(_ & _ & _ & Ff & prev & L & Ta);destruct B as(_ & _ & _ & Fg & prev' & L' & Tb).
rewrite L in L';injection L' as <-.
assert(f=g)as ->.
{ destruct f as[|i],g as[|j];cbn in Ff,Fg.
- reflexivity.
- destruct Fg as(_ & T2 & _);rewrite Ff in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(_ & T2 & _);rewrite Fg in T2;injection T2 as T2;discriminate T2.
- destruct Ff as(Ii & _ & Ci);destruct Fg as(Ij & _ & Cj);rewrite Ci in Cj;injection Cj as Cj.
change(dimword 64)with 18446744073709551616 in Cj.
rewrite !N.mod_small in Cj by lia;subst;reflexivity. }
f_equal;exact(IH prev _ _ more Ta Tb).
Qed.
End Qz1279.

Module Qz127a.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qz9f Qza0 Qz9a Qzc4e Qzc4f Qzc50 Qzc3e Qzc3d Qz5e Qz5c Qz61 Qz5f Qz4b Qzc3f Qz8d4 Qz89a Qz3c Qz159 Qz1b Qz1 Qz17.
Import finite_map.
Import panSem.
Import Qzc54 Qzc59 Qz61 Qz5f Qz4b Qz5c Qzc3f Qzc4f Qzc3e Qzc50 Qzc3d Qz8d4 Qz89a Qzc4c Qz3c Qz1 Qz3e Qz17 Qz63 Qz49.
Import Qzc51 Qzc5a Qz1248 Qz1258 Qz1260 Qz125e Qzb55 Qz5e Qz8b Qz9f Qzc4e Qz46 Qz40c Qz427 Qz1035.
Import Qz1261 Qz1263 Qz125d Qz909 Qzb4.
Import Qz1262 Qz90e Qz908.
Open Scope N_scope.
Local Opaque evaluate.
Theorem resume_iteration_paths {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s top_key top ->has_word s empty_mode(n2w 0) ->
has_word s(strlit "result")child ->live_child live child ->
has_word s(strlit "db")db ->has_word s go_key(n2w 1) ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
witness_forest s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays (memory s) top(frame::rest) kinds live ->
protected_witness_database s db arr n lo hi end_db ->
witness_range_separated 0 (w2n end_db)kinds live ->
hi<=w2n hp ->w2n end_db<=w2n hp ->
asm_extras s top(frame::rest)0 live kinds hi ->(forall n,live n ->n<>n2w 0) ->hi<=heapEnd ->
separated_graph_paths s(w2n hp)live kinds ->record_paths s top(frame::rest)(w2n hp)live kinds ->
evaluate(snd witness_loop,s)=(None,t) ->
exists next parent frames mode ks more,
w2n hp<=w2n next /\arena_pointers t next fp sp /\ordered_arenas next fp sp /\
has_word t top_key parent /\has_word t empty_mode(n2w mode) /\
has_word t(strlit "db")db /\has_word t go_key(n2w 1) /\
witness_chain(memory t)(w2n sp)scratchEnd parent frames /\
witness_forest t next lo hi ks more /\
active_witness_records t next lo hi ks more parent frames /\
separated_record_arrays (memory t) parent frames ks more /\
protected_witness_database t db arr n lo hi end_db /\
witness_range_separated 0 (w2n end_db)ks more /\
((mode=0 /\exists node,has_word t(strlit "result")node /\live_child more node) \/
(mode=2 /\exists f tail,frames=f::tail /\has_word t(strlit "slot")(n2w(witness_frame_item f)))) /\
asm_extras t parent frames mode more ks hi /\
separated_graph_paths t(w2n next)more ks /\record_paths t parent frames(w2n next)more ks /\
(forall L,L<=w2n hp ->path_cells_above s L live kinds ->record_above s top(frame::rest)L ->
path_cells_above t L more ks /\record_above t parent frames L).
Proof.
intros M Arena Order Top Mode Child Live Db Go Chain Forest Records Separated Owned Prefix Hi End Asm NZ HiE Paths RecP Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(DomT & _ & BeT & _).
pose proof Chain as ChainC.
destruct(hash_entry_extras s t hp fp sp top child db arr end_db n lo hi frame rest kinds live
M Arena Order Top Mode Child Live Chain Forest Records Separated Owned Prefix Run)
as(entry & last & Arm & Exit & Map & Ptrs & Ch & Trees & Records' & Sep & Owned' & Locals & WritesE & AboveE).
destruct(evaluate_invariants _ _ _ _ Arm)as(DomA & _ & BeA & _).
assert(DomL:memaddrs t=memaddrs last)by(rewrite Exit;reflexivity).
assert(BeL:be t=be last)by(rewrite Exit;reflexivity).
assert(MemL:memory t=memory last)by(rewrite Exit;reflexivity).
assert(DomE:memaddrs entry=memaddrs s)by(rewrite <-DomA,<-DomL;exact DomT).
assert(BeE:be entry=be s)by(rewrite <-BeA,<-BeL;exact BeT).
pose proof(w2n_lt hp)as HpL.
destruct(hash_writes_cells s entry hp live kinds(proj1 Forest)WritesE)as(ExE & HdE).
pose proof(paths_writes s entry(w2n hp)live kinds HpL DomE BeE ExE HdE Paths)as PathsE.
pose proof(record_paths_writes s entry(w2n sp)top(frame::rest)(w2n hp)live kinds ChainC HpL RecP DomE BeE ExE(fun a A _ _ _=>AboveE a A))as RecPE.
assert(ExL:forall fl lv kd a,memory t a<>memory last a ->live_node_cell lv kd a \/fl<=w2n a)
by(intros fl lv kd a Cg;exfalso;apply Cg;rewrite MemL;reflexivity).
assert(ToT:forall fl lv kd,fl<dimword 64 ->separated_graph_paths last fl lv kd ->separated_graph_paths t fl lv kd).
{ intros fl lv kd Cap Pl;apply(paths_writes last t fl lv kd Cap DomL BeL(ExL fl lv kd));[|exact Pl].
intros;rewrite MemL;split;reflexivity. }
assert(ToR:forall fl lv kd pa fs,fl<dimword 64 ->witness_chain(memory last)(w2n sp)scratchEnd pa fs ->
record_paths last pa fs fl lv kd ->record_paths t pa fs fl lv kd).
{ intros fl lv kd pa fs Cap Cl Rl;apply(record_paths_writes last t(w2n sp)pa fs fl lv kd Cl Cap Rl DomL BeL(ExL fl lv kd)).
intros;rewrite MemL;reflexivity. }
assert(AsmE:asm_extras entry top(frame::rest)0 live kinds hi).
{ destruct Asm as(XS & RecS & DupS & ResS).
pose proof(chain_cells_from_frame(memory s)(memory entry)(w2n sp)top(frame::rest)ChainC(fun a A _ _ _=>AboveE a A))as Cells.
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecE & BrsE).
split;[exact(extras_hash_writes s entry hp live kinds(proj1 Forest)XS WritesE)|split;[exact RecE|split;[rewrite BrsE;exact DupS|]]].
intros _ r R;pose proof(Locals(strlit "result")child ltac:(discriminate)Child)as CE.
unfold has_word in R,CE;rewrite CE in R;injection R as <-;rewrite BrsE;exact(ResS eq_refl child Child). }
assert(Final:forall name w,name<>strlit "hash" ->has_word last name w ->has_word t name w).
{ intros name w Ne W;rewrite Exit;apply leave_word;[congruence|exact W]. }
assert(RecordLeave:forall heap ks more parent frames,
active_witness_records last heap lo hi ks more parent frames ->
active_witness_records t heap lo hi ks more parent frames).
{ intros heap ks more parent frames Recorded.
apply(preserve_active_witness_records last t heap heap lo hi ks more ks more parent frames Recorded);
[reflexivity|intros node In;auto|intros a _;rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
assert(DatabaseLeave:protected_witness_database last db arr n lo hi end_db ->
protected_witness_database t db arr n lo hi end_db).
{ intros H;apply(protected_witness_database_keeps last t db arr n lo hi end_db H);
[rewrite Exit;reflexivity|rewrite Exit;reflexivity|intros a _;rewrite Exit;reflexivity]. }
assert(CE:forall L,path_cells_above s L live kinds ->path_cells_above entry L live kinds).
{ intros L Ab nd In Pb kx lx Kx Lx ax Ax;rewrite(proj1(HdE nd In Pb))in Kx;rewrite(proj2(HdE nd In Pb))in Lx;exact(Ab nd In Pb kx lx Kx Lx ax Ax). }
assert(RAE:forall L,record_above s top(frame::rest)L ->record_above entry top(frame::rest)L).
{ intros L RA;exact(record_above_keep s entry(w2n sp)top(frame::rest)L ChainC RA(fun a A _ _ _=>AboveE a A)). }
assert(CL:forall L lv kd,path_cells_above last L lv kd ->path_cells_above t L lv kd)
by(intros L lv kd C0;unfold path_cells_above;rewrite MemL;exact C0).
assert(RL:forall L pa fs,witness_chain(memory last)(w2n sp)scratchEnd pa fs ->record_above last pa fs L ->record_above t pa fs L)
by(intros L pa fs C0 R0;exact(record_above_keep last t(w2n sp)pa fs L C0 R0(fun a _ _ _ _=>f_equal(fun m=>m a)MemL))).
rewrite(enter_resume s top Mode Top (proj1 Chain))in Run.
assert(Db':has_word t(strlit "db")db).
{ unfold has_word;rewrite(Qz3e.framed_sound (strlit "db") resume_nonempty eq_refl s t None Run Logic.I).
exact Db. }
assert(Go':has_word t go_key(n2w 1)).
{ unfold has_word;rewrite(Qz3e.framed_sound go_key resume_nonempty eq_refl s t None Run Logic.I).
exact Go. }
assert(T:has_word entry top_key top)by exact(Locals top_key top ltac:(discriminate)Top).
assert(Md:has_word entry empty_mode(n2w 0))by exact(Locals empty_mode (n2w 0) ltac:(discriminate)Mode).
assert(R:has_word entry(strlit "result")child)by exact(Locals (strlit "result") child ltac:(discriminate)Child).
destruct frame as[|slot].
- destruct(ext_state_extras entry last hp fp sp top child db arr end_db n lo hi
rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix End AsmE HiE Arm)
as(parent & Rise & A & O & P & Mode' & Result & C & New & Active & S & Database & Disjoint & XL).
destruct(ext_state_paths entry last hp fp sp top child lo hi rest kinds live Map Ptrs Order T R Live Ch Trees PathsE RecPE Arm)as(PT & RT & CT).
pose proof Ch as(_ & LowE & _ & _ & saved & LinkE & _).
destruct(extension_resume_footprint entry last hp fp sp top saved Map Ptrs Order T LinkE LowE Arm)as(PS & _).
assert(PE:parent=saved)by(unfold has_word in P,PS;rewrite P in PS;injection PS as E;exact E).
subst parent;rewrite LinkE in RT;cbn[theWord]in RT.
exists(heap_next hp(n2w 56)),saved,rest,0,(extended_kind kinds hp extension_block),(fun node=>live node \/node=hp).
split;[exact Rise|split;[rewrite Exit;exact A|split;[exact O|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Disjoint|]]].
split;[left;split;[reflexivity|exists hp;split;[apply Final;[discriminate|exact Result]|right;right;reflexivity]]|].
split;[apply(asm_transfer last t saved rest 0 _ _ hi XL);[rewrite Exit;reflexivity|]|].
{ intros _ r Rt;pose proof(Final(strlit "result")hp ltac:(discriminate)Result)as Ht;unfold has_word in Rt,Ht;rewrite Ht in Rt;injection Rt as <-;exact Result. }
split;[exact(ToT _ _ _(w2n_lt _)PT)|split;[exact(ToR _ _ _ _ _(w2n_lt _)C RT)|]].
intros L _ Ab RA;destruct(CT L(CE L Ab)(RAE L RA))as(C1 & R1);rewrite LinkE in R1;cbn[theWord]in R1.
exact(conj(CL _ _ _ C1)(RL _ _ _ C R1)).
- destruct(branch_state_extras entry last hp fp sp top child db arr end_db n lo hi
slot rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Owned' Prefix Hi End AsmE NZ HiE Arm)
as(parent & frames & mode & P & Mode' & A & C & New & Active & S & Database & Cases & XB).
destruct(branch_state_paths entry last hp fp sp top child lo hi slot rest kinds live Map Ptrs Order T Md R Live Ch Trees Records' Sep Hi PathsE RecPE Arm)as(PT & CB & RF).
pose proof(ToT _ _ _ HpL PT)as PT'.
pose proof(ToR _ _ _ _ _ HpL C(proj1(RF parent frames P C)))as RT'.
assert(CT':forall L,L<=w2n hp ->path_cells_above s L live kinds ->record_above s top(BranchFrame slot::rest)L ->
path_cells_above t L live kinds /\record_above t parent frames L).
{ intros L _ Ab RA;exact(conj(CL _ _ _(CB L(CE L Ab)))(RL _ _ _ C(proj2(RF parent frames P C)L(RAE L RA)))). }
exists hp,parent,frames,mode,kinds,live.
split;[reflexivity|split;[rewrite Exit;exact A|split;[exact Order|]]].
split;[apply Final;[discriminate|exact P]|split;[apply Final;[discriminate|exact Mode']|]].
split;[exact Db'|split;[exact Go'|]].
split;[rewrite Exit;exact C|split;[rewrite Exit;exact New|split;[apply RecordLeave;exact Active|]]].
split;[rewrite Exit;exact S|split;[apply DatabaseLeave;exact Database|split;[exact Prefix|]]].
destruct Cases as[(-> & node & Node & In)|(-> & j & Frames & Slot)].
+ split;[left;split;[reflexivity|exists node;split;[apply Final;[discriminate|exact Node]|exact In]]|].
split;[apply(asm_transfer last t parent frames 0 _ _ hi XB);[rewrite Exit;reflexivity|]|exact(conj PT'(conj RT' CT'))].
intros _ r Rt;pose proof(Final(strlit "result")node ltac:(discriminate)Node)as Ht;unfold has_word in Rt,Ht;rewrite Ht in Rt;injection Rt as <-;exact Node.
+ split;[right;split;[reflexivity|exists(BranchFrame j),rest;split;[exact Frames|apply Final;[discriminate|exact Slot]]]|].
split;[apply(asm_transfer last t parent frames 2 _ _ hi XB);[rewrite Exit;reflexivity|intro E;discriminate E]|exact(conj PT'(conj RT' CT'))].
Qed.
End Qz127a.

Module Qz127b.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz17 Qz5f Qz4b Qz63 Qz46 Qzaa Qzad Qz368 Qzb0 Qza8 Qzac Qza1 Qz64 Qz9a Qzc3b Qz65 Qz366 Qz87a Qza0 Qzc3c Qz1273.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Local Lemma descriptor_field_write {F}(s t:state 64 F) q writes arr program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64) writes ->
(forall old,offset_value writes 24 old=panSem.Word arr) ->
store_trace s q(built_record q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros Fits Arr Trace Run.
destruct(store_trace_sound s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,read_written_offset;[apply Arr|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma length_field_write {F}(s t:state 64 F) q writes len program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64) writes ->
(forall old,offset_value writes 56 old=panSem.Word len) ->
store_trace s q(built_record q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 56)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(store_trace_sound s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,read_written_offset;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma key_field_write64 {F}(s t:state 64 F) q writes len program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64) writes ->
(forall old,offset_value writes 64 old=panSem.Word len) ->
store_trace s q(built_record q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 64)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(store_trace_sound s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,read_written_offset;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Local Lemma key_field_write72 {F}(s t:state 64 F) q writes len program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64) writes ->
(forall old,offset_value writes 72 old=panSem.Word len) ->
store_trace s q(built_record q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 72)%w=panSem.Word len.
Proof.
intros Fits Len Trace Run.
destruct(store_trace_sound s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,read_written_offset;[apply Len|vm_compute;reflexivity|exact Fits].
Qed.
Theorem returned_witness_extension_record_keys {F}(s t:state 64 F) hp fp sp arr ptr len path plen flag lo hi out:
code s=guest_table ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "arr")arr ->w2n arr+32<=w2n hp ->
has_word s(strlit "p")ptr ->has_word s(strlit "n")len ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]) ->
bounded_descriptors s arr 2 lo hi ->
evaluate(extension_arm,s)=(Some(panSem.Return out),t) ->
exists q,out=built_record q /\record_descriptor_array t q arr 2 lo hi /\
memory t(q+n2w 8)%w=panSem.Word(n2w 1) /\memory t(q+n2w 56)%w=panSem.Word len /\
memory t(q+n2w 64)%w=panSem.Word path /\memory t(q+n2w 72)%w=panSem.Word plen.
Proof.
intros C Ptr O Arr Space P N Cn Rows Run.
pose proof(extension_record_heap s t hp fp sp arr ptr len path plen flag out C Ptr O Arr P N Cn Run)as Keep.
apply after_mpt_guard in Run;[|exact C].
assert(Ready:forall (z u:state 64 F) q,
let entry:=set_var (strlit "rec")(ValWord q)(set_locals(locals s)z) in
w2n q+88<=dimword 64 ->
evaluate(frame_init(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=built_record q /\
(memory u(q+n2w 24)%w=panSem.Word arr /\memory u(q+n2w 8)%w=panSem.Word(n2w 1) /\memory u(q+n2w 56)%w=panSem.Word len /\
memory u(q+n2w 64)%w=panSem.Word path /\memory u(q+n2w 72)%w=panSem.Word plen) /\
forall a,outside_allocation q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:has_word entry(strlit "rec")q /\has_word entry(strlit "arr")arr /\
has_word entry(strlit "p")ptr /\has_word entry(strlit "n")len /\
FLOOKUP(locals entry)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]))
by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as (Q & A & Ps & Ns & Word).
destruct(initialized_extension_record entry u q arr ptr len path plen flag out Q A Ps Ns Word Fit Tail)
as(Val & _ & Tag & Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(descriptor_field_write entry u q (extension_writes arr ptr len path plen) arr _ out
ltac:(repeat constructor) ltac:(reflexivity) (extension_trace _ _ _ _ _ _ _ _ Q A Ps Ns Word) Tail).
- split;[exact Tag|].
split;[exact(length_field_write entry u q (extension_writes arr ptr len path plen) len _ out
ltac:(repeat constructor) ltac:(reflexivity) (extension_trace _ _ _ _ _ _ _ _ Q A Ps Ns Word) Tail)|].
split;[exact(key_field_write64 entry u q (extension_writes arr ptr len path plen) path _ out
ltac:(repeat constructor) ltac:(reflexivity) (extension_trace _ _ _ _ _ _ _ _ Q A Ps Ns Word) Tail)|].
exact(key_field_write72 entry u q (extension_writes arr ptr len path plen) plen _ out
ltac:(repeat constructor) ltac:(reflexivity) (extension_trace _ _ _ _ _ _ _ _ Q A Ps Ns Word) Tail). }
destruct(scratch_record_footprint (strlit "rec") s t hp fp sp out _ C Ptr O Ready Run)
as(q & u & Val & Mem & (Field & Tag & Len56 & K64 & K72) & _).
exists q;split;[exact Val|split;[split|rewrite Mem;exact(conj Tag(conj Len56(conj K64 K72)))]].
- rewrite Mem;exact Field.
- exact(older_heap_keeps_descriptors s t arr 2 hp lo hi Keep Space Rows).
Qed.
End Qz127b.

Module Qz127c.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb81 Qzb6d Qzb61 Qzb6c Qzb58 Qzb7f Qz77 Qz3c8 Qz921 Qz8d4 Qz400 Qz5f Qz162 Qzb42 Qz42a Qz3c Qz3cc Qz3f1 Qz37e Qz61 Qz3f6 Qz3f5.
Import Parameters.
Import Qzb70 Qzb75 Qzb77 Qzb7a Qzb6d Qzb80 Qzb7b Qzb7f Qzb6c Qzb61 Qz921 Qzb58 Qz3c8 Qz37e Qz5f Qz358 Qz3cb Qz8d4 Qz400 Qzb42 Qzb7d Qz3c6 Qz3cc Qz191 Qz61.
Import alignment.
Import Qzb7b Qzb7f Qz620 Qz61f.
Import Qz3f5.
Import Qzb5a Qz3c9.
Import Qzb73 Qzb74 Qzb6f Qzb6d Qz5f Qzb72 Qz4a.
Import Qzb47 Qzb43 Qz40a Qz43b.
Import Qzb76 Qzb6c Qzb42 Qz61.
Import Qzb68 Qzb69 Qzb6a Qzb5e Qz89f Qz623 Qz3ce Qz2a5 ProtectedGlobal.
Import Qzb67 Qz619.
Import Qzb59 Qzb33 Qzb55 Qz8d5 Qz87c Qz895 Qz908 Qz909 Qz90e Qz6be Qz6bc Qz54c.
Import Qz18 Qz358 Qzb7e Qzb79 Qz3cc Qz3c8 Qz37e.
Import Qzb7c Qz2 Qz387.
Import Qz684.
Import Qzb7d Qz3c Qz305.
Import Qzb78 Qz77 Qz3cb Qz191 Qz427 Qz40c Qz89a Qz39b Qz3f1 Qz3c5.
Import Qzb5f Qzb61 Qzb5d Qzb6b Qzb58 Qz42a Qz921 Qz8d4 Qz162 Qz400 Qz3f2.
Import Qz869.
Import finite_map alist.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz881 Qz883 Qz62b.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz31c Qz31f.
Import Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz400 Qz39b Qz3fc Qz3fa Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.

Import Qz40d Qz407 Qz427 Qzb42.
Import Qz50e Qz3c8 Qz3f6.
Import Qzb47 Qzb46 Qz61e Qz8c.
Import Qzb5d Qzb5e Qz620 Qz61f Qz921 Qz909.
Import Qzb67 Qzb55 Qzb33 Qzb59 Qz8d4 Qz39b Qz42a Qz619 Qz400 Qz3f2 Qz162.
Import panSem.
Import asm.
Import Qzc21 Qzb78 Qz346 Qz684 Qz2f9.
Import Qzb58 Qz42a Qz61f Qz3f3 Qz921 Qz162 Qz5f Qz400 Qz427 Qz3f7 Qz425 Qz89f.
Import Qzb82 Qzb81 Qzb80 Qzb7b Qzb74 Qzb75 Qzb76 Qzb77 Qzb6b Qzb69 Qzb5a Qzb7f Qzb7d Qzb7c Qzb7e Qzb79 Qzb6c Qzb47 Qzb5d Qzb46 Qzb5f Qzb6a Qz102b Qzb61 Qz1033 Qzc3f Qzc3e.
Import Qzb33 Qz8d4 Qz39b Qz40c.
Import Qz3 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d.
Import Qz15d Qz4b Qz63 Qz5 Qz64 Qz15c.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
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
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3e Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz61 Qz3f1 Qz9a Qz3f4 Qz3f6 Qz3cb Qz3c8 Qz7a Qz37e Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz426 Qz423.
Import Qz412 Qz41a Qz422 Qz3bd.
Import Qz40c Qz61a Qz61d Qz402 Qz407 Qz408 Qz40d.
Import Qz61e Qz620 Qz61f Qz40a Qz357 Qz356.
Import Qz4a Qz71 Qz3ce Qz3c9 Qz3f5 Qz358 Qz94 Qz77 Qz2f9.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qzb59 Qz619.
Import Qzb55 Qzb33 Qz8d4 Qz39b Qz42a Qz624 Qzb46 Qz622 Qz3fa Qz400 Qz3f2 Qz162 Qz909.
Import Base.
Import Qz346 Qz29f Qz46b Qzc00.
Import Qzb59 Qz623 Qz8d5 Qzb67 Qzb5e.
Import Qz1034 Qz1035 Qz872 Qz5e1 Qzb55 Qzb56 Qzb57 Qz3dd Qz328.
Import Qzc35 Qzc36 Qz50f Qz8cf.
Import Qzc39 Qz397.
Import Qz68 Qza1 Qz97.
Import Qzc3a Qz369 Qzad Qza6 Qzaa.
Import Qzb3 Qz360 Qzb2 Qz64 Qzb1 Qzb0 Qz36a Qzaf Qzac Qz7f Qz65 Qzc3b Qz4c Qz4d.
Import Qzc49 Qzc4b Qzc47 Qzc3c Qzc15 Qzc03 Qz5 Qz195 Qz50 Qz6c Qz8c.
Import Qzc51 Qzc54 Qzc59 Qz9f Qz63.
Import Qzc4f Qz62 Qz88 Qz3e Qz159 Qz366 Qz60.
Import Qz5d Qz131 Qzb9 Qz5c Qz5e Qz61 Qzc50 Qzc3d Qz18 Qz1b Qz3c Qz71 Qzae Qz49.
Import Qz36b Qzc33 Qza2 Qz39b Qz8db Qz427 Qz40c Qzc01 Qzc34 Qzb33.
Import Qzc42 Qz9ae Qzc5f Qzc41 Qz9a9 Qz9ac Qz9ad Qzc14 Qz5f Qz4b Qz3 Qz1 Qz17 Qz8d4 Qz2f5 Qzc63.

Import Qzc61 Qzc40 Qz89a Qzc3e Qz40a Qz162 Qz46.
Import Qzc37 Qzc45 Qzc46 Qzc4c Qzc5a Qzc5b Qzc5c Qzc3f Qzc64 Qzc60 Qzc62 Qz1037.
Import Qz1262 Qz90e Qz908.
Open Scope N_scope.
Import Qzc45 Qzb3 Qz360 Qzb2 Qz64 Qzae Qzb1 Qzb0 Qz5c Qzc3d Qzc3c Qzb9 Qz61 Qz5e Qz62 Qz5f Qz4b Qz36a Qzaf Qzac Qzc3f Qzc34 Qzc01 Qz39b Qz8d4 Qz89a Qzc14 Qzc15 Qz162 Qz46 Qz3 Qz17 Qz5 Qz1 Qz3c Qz1b Qz7f Qz366 Qz65 Qzc3b Qz159 Qz4c Qz4d Qz60 Qzc3e.
Import Qz1248 Qz1274 Qz125d Qz909 Qz1275 Qz127b Qz1263 Qz368 Qz908 Qz87c Qz895 Qz125b Qz125c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Lemma trie_blocks_raise hp upper kinds live:
hp<=upper ->trie_blocks hp live kinds ->trie_blocks upper live kinds.
Proof.
intros Grow [Fit Sep];split;[intros n In;exact(N.le_trans _ _ _ (Fit n In)Grow)|exact Sep].
Qed.
Local Lemma fresh_kind_extends (hp base:word 64) kinds live kind:
trie_blocks(w2n hp)live kinds ->w2n hp<=w2n base ->
forall node,live node ->(live node \/node=base) /\extended_kind kinds base kind node=kinds node.
Proof.
intros(Fit & _) Grow n In;split;[left;exact In|].
unfold extended_kind;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn [trie_block_bytes]in Fit;lia.
Qed.
Local Example witness_list_binding_shape:list_site=witness_list_binding.
Proof. reflexivity. Qed.
Local Example list_slices_lookup:
FLOOKUP guest_table(strlit "rlp_list_to_slices")=
Some([(strlit "p",One);(strlit "len",One)],(function_body guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma list_slice_call_args(data rem:word 64):
lookup_code guest_table(strlit "rlp_list_to_slices")[ValWord data;ValWord rem]=
Some(function_body guestFn_rlp_list_to_slices,
(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord rem),Comb[One;One])).
Proof.
unfold lookup_code;rewrite list_slices_lookup.
match goal with |- (if ?test then _ else _)=_ =>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end.
Qed.
Local Lemma step_same_frame_sp (m:word_heap) q f g:
frame_fields m q f ->frame_fields m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn [frame_fields];try reflexivity.
- intros A (_ & B & _);rewrite A in B;discriminate B.
- intros (_ & A & _) B;rewrite A in B;discriminate B.
- intros (I & _ & A) (J & _ & B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by
(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.
Theorem decoded_step_record_paths {F}(s t:state 64 F)
(hp fp sp input size:word 64) lo hi kinds live out:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
witness_forest s hp lo hi kinds live ->decoded_extras s live kinds ->separated_graph_paths s(w2n hp)live kinds ->
evaluate(function_body guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
exists next ks more,heap_ptr_at t next /\w2n hp<=w2n next /\
witness_forest t next lo hi ks more /\
(forall n,live n ->more n /\ks n=kinds n) /\
witness_nodes_added_above(w2n hp)live more /\
witness_step_fields t next lo hi ks more out /\decoded_extras t more ks /\separated_graph_paths t(w2n next)more ks /\
(forall L,L<=w2n hp ->path_cells_above s L live kinds ->path_cells_above t L more ks) /\
(forall q,out=built_record q ->frame_fields(memory t)q ExtensionFrame ->exists key len,
memory t(q+n2w 64)%w=panSem.Word key /\memory t(q+n2w 72)%w=panSem.Word len /\
(len=n2w 0 \/nibble_slice t key len(w2n next)) /\disjoint_cells(nibble_cells key(w2n len))(live_node_cell more ks) /\
(forall a,nibble_cells key(w2n len)a ->w2n hp<=w2n a)).
Proof.
intros M Arena Order P N Low High Upper (Layout & Graph & Values) Extras Paths Run.
destruct(evaluate_invariants _ _ _ _ Run)as(DomR & _ & BeR & _).
pose proof(decode_step_old_heap s t hp fp sp input size out M Arena Order P N Run)as Keep.
pose proof(decoded_extras_old s t hp live kinds Layout Extras Keep)as OldX.
pose proof Order as(HBase & HCap & _ & _ & _ & HAl & _).
assert(Below:forall n,live n ->w2n n+trie_block_bytes(kinds n)<=w2n hp)by exact(proj1 Layout).
pose proof(preserve_older_witness_graph _ _ hp _ _ Layout Graph Keep)as Structure.
pose proof(preserve_older_witness_values _ _ hp lo hi _ _ Layout Values Keep)as Payload.
destruct(decoded_step_rows_be s t hp fp sp input size lo hi out M Arena Order
P N Low High Upper Run)
as[(Empty & End)|(count & entry & final & Map & Pointers & ArenaOrder & Size & Arr & Rows & Pe & Ne & BeE & Mem & G & Case)].
{ exists hp,kinds,live;split;[exact(proj1 End)|split;[lia|]].
split;[exact(conj Layout(conj Structure Payload))|split;[intros q Q;auto|]].
split;[intros q Q;now left|].
split;[left;exists(n2w 0);split;[exact Empty|left;reflexivity]|split;[exact OldX|]].
split;[intros q Q Pb;exact(old_paths_survive s t hp hp live kinds live kinds Paths Layout HAl(N.le_refl _)DomR BeR Keep(fun n I=>or_introl I)(fun n I=>eq_refl)q Q Pb)|].
split;[intros Lb _ Ab q Q Pb kx lx Kx Lq ax Ax;exact(old_cells_survive s t hp Lb live kinds kinds Ab Layout Keep(fun _ _=>eq_refl)q Q Pb kx lx Kx Lq ax Ax)|].
intros q0 Hq _;rewrite Empty in Hq;unfold built_record in Hq;discriminate Hq. }
destruct Case as[(-> & Pair)|(-> & Branch)].
- change(w2n(n2w 2:word 64))with 2 in Pointers,ArenaOrder,Size,Rows.
set(list_end:=heap_next hp(n2w 32))in *.
destruct(pair_prefix_paths entry final list_end fp sp hp input size out Map Pointers ArenaOrder Arr Pe Ne Pair)
as(arm & end_arm & base & path & plen & flag & MappedArm & PtrArm & OrderArm & GrowArm &
OldCells & A & Ps & Ns & Compact & GArm & MArm & Arm & PathEq & PathFit & PathNib & BeArm).
change(w2n hp+32<=w2n list_end)in Size.
assert(Available:w2n hp+32<=w2n base)by lia.
pose proof(older_heap_keeps_descriptors entry arm hp 2 list_end lo hi OldCells Size Rows)as Descs.
destruct(pair_arms arm end_arm out Arm)as[Leaf|Extension].
+ destruct(decoded_leaf_keys arm end_arm base fp sp hp path plen flag input size lo hi out
MappedArm PtrArm OrderArm A Descs ltac:(pose proof(w2n_lt hp);lia) Compact Ps Ns Leaf)
as(ptr & len & Answer & Value & Length & L & H & Tag & Cache16 & K32 & K40 & LeafOld & LeafDom & LeafBe).
destruct(decode_leaf_node arm end_arm base fp sp path plen flag input size out MappedArm
PtrArm OrderArm Compact Ps Ns Leaf)as(_ & Room & Next & ONext & _).
set(next:=heap_next base(n2w 64))in *.
set(ks:=extended_kind kinds base leaf_block).
set(more:=fun n=>live n \/n=base).
pose proof(publish_witness_graph_node (memory t)(memory t)base(w2n next)lo hi kinds live leaf_block
(trie_blocks_raise (w2n hp) (w2n base) kinds live ltac:(lia) Layout)Room Structure Payload (fun _ _=>eq_refl)
ltac:(rewrite Mem,MArm;exact Tag) Logic.I
(fresh_witness_leaf_value (memory t)base lo hi ptr len
ltac:(rewrite Mem,MArm;exact Value)ltac:(rewrite Mem,MArm;exact Length)L H))
as(New & NewGraph & NewValue).
exists next,ks,more;split;[unfold heap_ptr_at;rewrite G,GArm;exact(proj1 Next)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q [Q| ->];[now left|right;lia]|].
split;[left;exists base;split;[exact Answer|right;right;reflexivity]|].
pose proof OrderArm as(BLo & _ & _ & _ & _ & BAl & _);pose proof ONext as(_ & NHi & _).
split.
2:{ split;[|split;[|intros q0 Hq _;rewrite Answer in Hq;unfold built_record in Hq;discriminate Hq]].
2:{ intros Lb LeL Ab q [Q| ->] Pb kx lx Kx Lq ax Ax.
- refine(old_cells_survive s t hp Lb live kinds(extended_kind kinds base leaf_block)Ab Layout Keep _ q Q Pb kx lx Kx Lq ax Ax).
intros r R;unfold extended_kind;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(trie_minimum_block(kinds base));lia|reflexivity].
- rewrite Mem,MArm,K32 in Kx;injection Kx as <-;rewrite Mem,MArm,K40 in Lq;injection Lq as <-.
pose proof HAl as HA8;apply aligned_w2n in HA8;change(w2n hp mod 8=0)in HA8.
assert(Fit:w2n hp<=w2n path /\w2n path+w2n plen<dimword 64)by(pose proof(w2n_lt base);subst path;lia).
pose proof(nibble_cells_floor path plen(w2n hp)ax HA8(proj1 Fit)(proj2 Fit)Ax);lia. }
pose proof OrderArm as(_ & _ & _ & _ & _ & BAl2 & _).
assert(MemT:forall a,memory t a=memory end_arm a)by(intro a;rewrite Mem,MArm;reflexivity).
intros q [Q| ->] Pb.
-- apply(old_paths_survive s t hp next live kinds(fun n=>live n \/n=base)(extended_kind kinds base leaf_block) Paths Layout HAl ltac:(lia) DomR BeR Keep);
[intros r [R| ->];[now left|right;lia]|intros r R;try unfold ks;try unfold more;unfold extended_kind;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(trie_minimum_block(kinds base));lia|reflexivity]|exact Q|exact Pb].
-- exists path,plen;split;[rewrite MemT;exact K32|split;[rewrite MemT;exact K40|split]].
++ right;split;[subst path;lia|].
apply(nibble_prefix_frame arm t path(w2n plen)base);
[rewrite DomR,(proj2 M),(proj2 MappedArm);reflexivity|rewrite BeR,BeArm,BeE;reflexivity|
intros a A0;rewrite MemT;exact(LeafOld a A0)|subst path;lia|exact BAl2|pose proof(w2n_lt plen);lia|pose proof(w2n_lt base);subst path;lia|exact PathNib].
++ subst path;apply(new_path_disjoint list_end plen base live kinds _ _ hp);[lia|lia|exact Layout|exact HAl|intros r [R| ->];[now left|now right]|].
intros r R;try unfold ks;try unfold more;unfold extended_kind;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(trie_minimum_block(kinds base));lia|reflexivity]. }
apply(decoded_extras_extend t live kinds base leaf_block OldX).
* intro Lb;pose proof(Below base Lb);pose proof(trie_minimum_block(kinds base));lia.
* exact BAl.
* apply fresh_cache_domain;[exact BLo|lia|exact BAl].
* rewrite Mem,MArm,Cache16;cbn[theWord];change heapEnd with 33806089704;change scratchStart with 2952790016 in HCap;lia.
* exact Logic.I.
+ destruct(returned_witness_extension_record arm end_arm base fp sp hp input size path plen
(ValWord flag)lo hi out(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)
as(record & Answer & Record & _).
destruct(extension_record_owner arm end_arm base fp sp(n2w 0)[]hp input size path plen
(ValWord flag)out(proj1 MappedArm)PtrArm OrderArm eq_refl Logic.I A Ps Ns Compact Extension)
as((fresh & Ret & _ & _ & _ & End & _ & Fields & _) & _).
rewrite Answer in Ret;unfold built_record in Ret;injection Ret as Match;subst fresh.
exists base,kinds,live.
split;[unfold heap_ptr_at;rewrite G,GArm;exact(proj1 End)|split;[lia|]].
split;[exact(conj(trie_blocks_raise (w2n hp) (w2n base) kinds live ltac:(lia) Layout)(conj Structure Payload))|
split;[intros q Q;auto|]].
split;[intros q Q;now left|].
split;[|split;[exact OldX|split;[intros q Q Pb;exact(old_paths_survive s t hp base live kinds live kinds Paths Layout HAl ltac:(lia) DomR BeR Keep(fun n I=>or_introl I)(fun n I=>eq_refl)q Q Pb)|
split;[intros Lb _ Ab q Q Pb kx lx Kx Lq ax Ax;exact(old_cells_survive s t hp Lb live kinds kinds Ab Layout Keep(fun _ _=>eq_refl)q Q Pb kx lx Kx Lq ax Ax)|]]]].
2:{ intros q0 Hq _.
destruct(returned_witness_extension_record_keys arm end_arm base fp sp hp input size path plen(ValWord flag)lo hi out
(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)as(q1 & A1 & _ & _ & _ & K64 & K72).
rewrite Hq in A1;unfold built_record in A1;injection A1 as E;rewrite <-E in K64,K72.
pose proof(extension_record_heap arm end_arm base fp sp hp input size path plen(ValWord flag)out(proj1 MappedArm)PtrArm OrderArm A Ps Ns Compact Extension)as ArmOld.
pose proof OrderArm as(_ & _ & _ & _ & _ & BAl2 & _).
exists path,plen;split;[rewrite Mem,MArm;exact K64|split;[rewrite Mem,MArm;exact K72|split]].
- right;split;[subst path;lia|].
apply(nibble_prefix_frame arm t path(w2n plen)base);
[rewrite DomR,(proj2 M),(proj2 MappedArm);reflexivity|rewrite BeR,BeArm,BeE;reflexivity|
intros a A0;rewrite Mem,MArm;exact(ArmOld a A0)|subst path;lia|exact BAl2|pose proof(w2n_lt plen);lia|pose proof(w2n_lt base);subst path;lia|exact PathNib].
- split;[subst path;apply(new_path_disjoint list_end plen base live kinds live kinds hp);[lia|lia|exact Layout|exact HAl|intros r R;now left|intros r R;reflexivity]|].
intros a A0;pose proof HAl as HA8;apply aligned_w2n in HA8;change(w2n hp mod 8=0)in HA8.
assert(Fit:w2n hp<=w2n path /\w2n path+w2n plen<dimword 64)by(pose proof(w2n_lt base);subst path;lia).
exact(nibble_cells_floor path plen(w2n hp)a HA8(proj1 Fit)(proj2 Fit)A0). }
right;exists ExtensionFrame,record,hp;split;[exact Answer|split;[now left|split;[exact Available|]]].
split.
* unfold record_descriptor_array,bounded_descriptors,descriptor in *;rewrite Mem,MArm;exact Record.
* split;[exact Logic.I|split;[rewrite Mem,MArm;exact Fields|]].
intros q Q;left;exact(proj1 Layout q Q).
- change(w2n(n2w 17:word 64))with 17 in Pointers,ArenaOrder,Size,Rows.
set(base:=heap_next hp(n2w 272))in *.
change(w2n hp+272<=w2n base)in Size.
destruct(returned_witness_branch_fields entry final base fp sp hp input size lo hi out
Map Pointers ArenaOrder Arr Size Pe Ne Rows Branch)as(record & Answer & Record & Link & Tag & Zeros).
destruct(decode_branch_node entry final base fp sp(n2w 0)[]hp input size out Map Pointers
ArenaOrder eq_refl Logic.I Arr Pe Ne Branch)as((fresh & Ret & _ & _ & _ & End & ONext & Fields & _) & _).
rewrite Answer in Ret;unfold built_record in Ret;injection Ret as Match;subst fresh.
set(next:=heap_next base(n2w 176))in *.
assert(Room:w2n base+176<=w2n next).
{ pose proof(proj1(proj2 ArenaOrder))as B;change(w2n base<=2952790016)in B.
exact(proj1(rounded_heap_interval base 176 ltac:(change(w2n base+176+7<18446744073709551616);lia))). }
assert(NextEdges:stored_edges(fun n=>live n \/n=base)branch_block(memory t)base).
{ intros j J;left;unfold slot_at,slot_address.
rewrite Mem;replace(32+j*8)with(8*(4+j))by lia;rewrite Zeros by lia;reflexivity. }
assert(Zero:memory t(base+n2w 168)%w=panSem.Word(n2w 0)).
{ rewrite Mem;exact(Zeros 21 ltac:(lia)). }
pose proof(publish_witness_graph_node (memory t)(memory t)base(w2n next)lo hi kinds live branch_block
(trie_blocks_raise (w2n hp) (w2n base) kinds live ltac:(lia) Layout)Room Structure Payload(fun _ _=>eq_refl)
ltac:(rewrite Mem;exact Tag)NextEdges(fresh_witness_branch_value _ _ _ _ Zero))
as(New & NewGraph & NewValue).
exists next,(extended_kind kinds base branch_block),(fun n=>live n \/n=base).
split;[unfold heap_ptr_at;rewrite G;exact(proj1 End)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q [Q| ->];[now left|right;lia]|].
split.
2: { pose proof ONext as(_ & NHi & _).
assert(BAl:aligned 3 base)by(unfold base,heap_next;apply aligned_align).
assert(Bnz:base<>n2w 0)by(intro Z;rewrite Z in Size;change(w2n(n2w 0:word 64))with 0 in Size;lia).
split.
2:{ split;[|split;[|intros q0 Hq Ff;rewrite Answer in Hq;unfold built_record in Hq;injection Hq as E;subst q0;
exact(match step_same_frame_sp(memory t)record ExtensionFrame(BranchFrame 0)Ff ltac:(rewrite Mem;exact Fields)with eq_refl=>Logic.I end)]].
2:{ intros Lb _ Ab q [Q| ->] Pb kx lx Kx Lq ax Ax.
- refine(old_cells_survive s t hp Lb live kinds(extended_kind kinds base branch_block)Ab Layout Keep _ q Q Pb kx lx Kx Lq ax Ax).
intros r R;unfold extended_kind;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(trie_minimum_block(kinds base));lia|reflexivity].
- exfalso;unfold extended_kind in Pb;destruct(decide(base=base))as[_|Nb];[destruct Pb as[E|E];discriminate E|exact(Nb eq_refl)]. }
intros q [Q| ->] Pb.
- apply(old_paths_survive s t hp next live kinds(fun n=>live n \/n=base)(extended_kind kinds base branch_block) Paths Layout HAl ltac:(lia) DomR BeR Keep);
[intros r [R| ->];[now left|right;lia]|intros r R;try unfold ks;try unfold more;unfold extended_kind;destruct(decide(r=base))as[->|];[pose proof(Below base R);pose proof(trie_minimum_block(kinds base));lia|reflexivity]|exact Q|exact Pb].
- exfalso;unfold extended_kind in Pb;destruct(decide(base=base))as[_|Nb];[destruct Pb as[E|E];discriminate E|exact(Nb eq_refl)]. }
apply(decoded_extras_extend t live kinds base branch_block OldX).
* intro Lb;pose proof(Below base Lb);pose proof(trie_minimum_block(kinds base));lia.
* exact BAl.
* apply fresh_cache_domain;[lia|lia|exact BAl].
* rewrite Mem;replace 16 with(8*2)by lia;rewrite Zeros by lia;cbn[theWord];change heapEnd with 33806089704;cbn;lia.
* intros j J;unfold slot_at,slot_address;rewrite Mem;replace(32+j*8)with(8*(4+j))by lia;rewrite Zeros by lia;cbn[theWord];intro E;apply Bnz;symmetry;exact E. }
right;exists(BranchFrame 0),record,hp;split;[exact Answer|split;[now right|]].
split;[change(w2n hp+272<=w2n next);lia|].
split.
+ unfold record_descriptor_array,bounded_descriptors,descriptor in *;rewrite Mem;exact Record.
+ split.
* exists base;split;[right;reflexivity|split;[unfold extended_kind;destruct(decide _);congruence|rewrite Mem;exact Link]].
* split;[rewrite Mem;exact Fields|].
intros q [Q| ->].
-- left;rewrite(proj2(fresh_kind_extends hp base kinds live branch_block Layout ltac:(lia)q Q)).
exact(proj1 Layout q Q).
-- right;change(w2n hp+272<=w2n base);exact Size.
Qed.
Import asm.
Local Lemma decode_arm_shape:
decode_arm=DecCall(strlit "d") (Comb [One;One]) (strlit "_decode_step")
[Var Local(strlit "db");Var Local(strlit "cur_p");Var Local(strlit "cur_n")] decode_tail.
Proof. reflexivity. Qed.
Local Lemma decoder_step_lookup:
FLOOKUP guest_table(strlit "_decode_step")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(function_body guestFn__decode_step,Comb [One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Lemma step_same_frame (m:word_heap) q f g:
frame_fields m q f ->frame_fields m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn [frame_fields];try reflexivity.
- intros A (_ & B & _);rewrite A in B;discriminate B.
- intros (_ & A & _) B;rewrite A in B;discriminate B.
- intros (I & _ & A) (J & _ & B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by
(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.
Local Lemma install_preserves_word {F}(s t:state 64 F) q top frame name w:
name<>top_key ->name<>strlit "slot" ->name<>empty_mode ->
FLOOKUP(locals s)(strlit "d")=Some(built_record q) ->
frame_fields(memory s)q frame ->w2n q+88<=dimword 64 ->
has_word s top_key top ->has_word s name w ->
evaluate(install_witness,s)=(None,t) ->has_word t name w.
Proof.
intros Top Slot Mode D Fields Fit T0 W Run.
destruct(seq_done _ _ _ _ Run)as(u & Link & More).
destruct(seq_done _ _ _ _ More)as(v & PutTop & More').
destruct(seq_done _ _ _ _ More')as(z & Select & PutMode).
destruct(store_keeps_bindings _ _ _ _ Link)as(L & _).
destruct(assignment_state _ _ _ _ PutTop)as(value & Value & ->).
cbn [eval] in Value;rewrite L,D in Value;injection Value as <-.
set(entry:=set_var top_key(ValWord q)u)in *.
assert(T:has_word entry top_key q)by apply bind_same.
assert(M:forall a,a<>q ->memory entry a=memory s a).
{ intros a Other.
unfold entry;cbn [set_var set_locals memory].
assert(Addr:eval s (Op asm.Add [pushed_pointer;panLang.Const(n2w 0)])=Some(ValWord q)).
{ cbn [pushed_pointer eval extra.OPT_MMAP];rewrite D.
change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(stored_word s u _ (Var Local top_key) q top Addr T0 Link))a Other). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
assert(Fields':frame_fields(memory entry)q frame).
{ destruct frame;cbn [frame_fields]in *;rewrite ?M by(apply Away;lia);exact Fields. }
rewrite(select_slot entry z q frame T Fields' Select)in PutMode.
destruct(assignment_state _ _ _ _ PutMode)as(value & _ & ->).
apply(bind_other _ empty_mode value name w ltac:(congruence)).
apply(bind_other _ (strlit "slot") (ValWord(first_slot frame)) name w ltac:(congruence)).
unfold entry;apply(bind_other _ top_key (ValWord q) name w ltac:(congruence)).
unfold has_word in *;rewrite L;exact W.
Qed.
Theorem decode_iteration_records {F}(s t:state 64 F)
(hp fp sp db originals top input size:word 64)n lo hi frames kinds live:
witness_configuration s hp fp sp top frames 1 ->
owned_witness_database s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
active_witness_records s hp lo hi kinds live top frames ->
separated_record_arrays (memory s) top frames kinds live ->
witness_forest s hp lo hi kinds live ->decoded_extras s live kinds ->separated_graph_paths s(w2n hp)live kinds ->record_paths s top frames(w2n hp)live kinds ->
has_word s(strlit "db")db ->
has_word s(strlit "cur_p")input ->has_word s(strlit "cur_n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(snd witness_loop,s)=(None,t) ->
exists next scratch top' frames' mode ks more,
w2n hp<=w2n next /\witness_configuration t next fp scratch top' frames' mode /\
owned_witness_database t db originals n lo hi /\
active_witness_records t next lo hi ks more top' frames' /\
separated_record_arrays (memory t) top' frames' ks more /\
witness_forest t next lo hi ks more /\
witness_nodes_added_above(w2n hp)live more /\old_heap_words s t hp /\
(forall n0,live n0 ->ks n0=kinds n0) /\
(forall k w,k<>top_key ->k<>empty_mode ->k<>strlit "result" ->k<>strlit "slot" ->
has_word s k w ->has_word t k w) /\
((mode=0 /\exists child,has_word t(strlit "result")child /\live_child more child) \/
(mode=2 /\exists f,frames'=f::frames /\
(f=ExtensionFrame \/f=BranchFrame 0) /\has_word t(strlit "slot")(first_slot f))) /\decoded_extras t more ks /\separated_graph_paths t(w2n next)more ks /\
record_paths t top' frames'(w2n next)more ks /\
(forall L,L<=w2n hp ->path_cells_above s L live kinds ->record_above s top frames L ->
path_cells_above t L more ks /\record_above t top' frames' L).
Proof.
intros (M & Ptrs & Order & Top & Mode & Chain & Owners & _) Owned Size Rows Separated Forest Extras Paths RecP
Db Input SizeArg Low High Cap Whole.
pose proof Whole as Run.
rewrite(enter_decode s Mode),decode_arm_shape in Run.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & u & Args & L & Call & Tail & Exit).
rewrite(proj1 M)in L.
destruct(decode_step_call _ _ _ _ (dec_clock s) z hp fp sp top frames val L M Ptrs Order Chain Owners Call)
as(next & Grow & Post).
cbn [extra.OPT_MMAP eval]in Args;rewrite Db,Input,SizeArg in Args;injection Args as <-.
unfold lookup_code in L;rewrite decoder_step_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _ (dec_clock s))in Call.
assert(P:has_word callee(strlit "p")input).
{ change(FLOOKUP (FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "p")=Some(ValWord input)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(N:has_word callee(strlit "n")size).
{ change(FLOOKUP (FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "n")=Some(ValWord size)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(KeepOld:forall a,w2n a+8<=w2n hp ->memory z a=memory s a)
by(exact(decode_step_old_heap callee z hp fp sp input size val M Ptrs Order P N Call)).
destruct(decoded_step_record_paths callee z hp fp sp input size lo hi kinds live val
M Ptrs Order P N Low High Cap Forest Extras Paths Call)
as(forest_heap & ks & more & Heap & _ & (Blocks & Graph & Values) & Extends & NewAbove & Fields & ExtZ & PathZ & CellZ & RecZ).
destruct(decode_iteration_slice s t hp fp sp top frames M Ptrs Order Top Mode Chain Owners Whole)
as(ScratchKeep & _).
assert(KeepRecords:forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a).
{ intros a A;apply ScratchKeep.
pose proof(active_record_observations_in_scratch top frames (memory s)(w2n sp)scratchEnd a
Chain ltac:(vm_compute;discriminate) A);lia. }
assert(Map:mapped t)by exact(mapped_preserved _ _ _ _ Whole M).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
pose proof Order as(_ & _ & _ & _ & _ & HAl & _).
assert(RecOld:(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->record_paths t top frames(w2n next)more ks).
{ intros Old;apply(record_paths_survive s t hp next(w2n sp)top frames live kinds more ks Chain RecP HAl Grow Dom Endian Old NewAbove(fun n0 H=>proj2(Extends n0 H)));
intros a A _ _ _;exact(ScratchKeep a A). }
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in *.
assert(D:FLOOKUP(locals entry)(strlit "d")=Some val)
by(unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(EntryWord:forall k w,k<>strlit "d" ->has_word s k w ->has_word entry k w).
{ intros k w Diff W;unfold entry;apply bind_other;[congruence|exact W]. }
assert(T:has_word entry top_key top)by exact(EntryWord top_key top ltac:(discriminate) Top).
assert(Leave:forall k w,k<>strlit "d" ->has_word u k w ->has_word t k w).
{ intros k w Diff W;rewrite Exit;apply leave_word;[congruence|exact W]. }
match goal with |- ?goal => assert(Finish:forall scratch new_top new_frames mode,
arena_pointers t next fp scratch ->ordered_arenas next fp scratch ->
heap_ptr_at z next ->
witness_chain(memory t)(w2n scratch)scratchEnd new_top new_frames ->
branch_owners(memory t)new_top new_frames(w2n next) ->
has_word t top_key new_top ->has_word t empty_mode(n2w mode) ->
live_mode t next new_frames mode ->
(forall a,w2n a+8<=w2n next ->memory t a=memory z a) ->
active_witness_records t next lo hi ks more top frames /\
separated_record_arrays (memory t) top frames ks more /\
(active_witness_records t next lo hi ks more new_top new_frames ->
separated_record_arrays (memory t) new_top new_frames ks more ->
(forall k w,k<>top_key ->k<>empty_mode ->k<>strlit "result" ->k<>strlit "slot" ->
has_word s k w ->has_word t k w) ->
((mode=0 /\exists child,has_word t(strlit "result")child /\live_child more child) \/
(mode=2 /\exists f,new_frames=f::frames /\
(f=ExtensionFrame \/f=BranchFrame 0) /\has_word t(strlit "slot")(first_slot f))) ->
record_paths t new_top new_frames(w2n next)more ks ->
(forall L,L<=w2n hp ->path_cells_above s L live kinds ->record_above s top frames L ->record_above t new_top new_frames L) ->
goal)) end.
{ intros q top' frames' mode Arena Order' Pointer Chain' Owners' Top' Mode' Ready Keep.
pose proof Order' as(_ & _ & _ & _ & _ & NextAl & _).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dw & _ & Bw & _);destruct(evaluate_invariants _ _ _ _ Call)as(Dc & _ & Bc & _).
assert(DomZ:memaddrs t=memaddrs z)by(rewrite Dw,Dc;reflexivity).
assert(BeZ:be t=be z)by(rewrite Bw,Bc;reflexivity).
assert(HeapEq:forest_heap=next).
{ unfold heap_ptr_at in Heap,Pointer;rewrite Pointer in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Fits;rewrite Keep by lia;exact(KeepOld a Fits). }
split;[exact(preserve_active_witness_records s t hp next lo hi kinds live ks more
top frames Rows Grow Extends Old KeepRecords)|].
split;[exact(old_record_arrays_stay_separated s t hp lo hi kinds live ks more
top frames Rows Separated NewAbove (fun n0 H=>proj2(Extends n0 H)) KeepRecords)|].
intros Active Sep Locals Choice RecT RAT.
exists next,q,top',frames',mode,ks,more;split;[exact Grow|].
split;[exact(conj Map(conj Arena(conj Order'(conj Top'(conj Mode'(conj Chain'(conj Owners' Ready)))))))|].
split.
- refine(owned_witness_database_keeps s t db originals n lo hi hp Owned (proj1 Ptrs)
_ Dom Endian _ _).
+ exists next;split;[exact(proj1 Arena)|split;[exact Grow|exact(proj1(proj2 Order'))]].
+ intros a _ Fits;exact(Old a Fits).
+ refine(descriptor_rows_stay s t originals hp n lo hi Size
(proj2(owned_witness_database_lookup s db originals n lo hi Owned)) _).
intros a _ Fits;exact(Old a Fits).
- split;[exact Active|split;[exact Sep|]].
split;[|exact(conj NewAbove(conj Old(conj (fun n0 H=>proj2(Extends n0 H))(conj Locals(conj Choice(conj(decoded_extras_old z t next more ks Blocks ExtZ Keep)
(conj(fun q Q Pb=>old_paths_survive z t next next more ks more ks PathZ Blocks NextAl(N.le_refl _)DomZ BeZ Keep(fun n I=>or_introl I)(fun n I=>eq_refl)q Q Pb)
(conj RecT(fun L Le Ab RA=>conj(fun q Q Pb kx lx Kx Lx ax Ax=>old_cells_survive z t next L more ks ks(CellZ L Le Ab)Blocks Keep(fun _ _=>eq_refl)q Q Pb kx lx Kx Lx ax Ax)(RAT L Le Ab RA))))))))))].
exact(conj Blocks(conj(preserve_older_witness_graph _ _ next _ _ Blocks Graph Keep)
(preserve_older_witness_values _ _ next lo hi _ _ Blocks Values Keep))). }
match goal with |- ?goal =>
assert(ReturnChild:forall child,val=panSem.RStruct [ValWord(n2w 0);ValWord child] ->
w2n child+32<=w2n next ->arena_pointers z next fp sp ->ordered_arenas next fp sp ->
witness_chain(memory z)(w2n sp)scratchEnd top frames ->
branch_owners(memory z)top frames(w2n next) ->goal)
end.
{ intros child Answer Fit Arena Ord Ch Own;rewrite Answer in D.
pose proof(child_decode_tail entry u child D Tail)as U.
assert(Mem:memory t=memory z)by(rewrite Exit,U;reflexivity).
assert(End:arena_pointers t next fp sp)by(rewrite Exit,U;exact Arena).
assert(Child:has_word t(strlit "result")child).
{ apply Leave;[discriminate|rewrite U].
apply(bind_other _ empty_mode (ValWord(n2w 0)) (strlit "result") child
ltac:(discriminate));apply bind_same. }
assert(Result:live_child more child).
{ destruct Fields as[(child' & Ans & In)|(f & rec & arr & Ans & _)];
rewrite Answer in Ans;[injection Ans as <-;exact In|unfold built_record in Ans;discriminate Ans]. }
assert(Top':has_word t top_key top).
{ apply Leave;[discriminate|rewrite U].
apply(bind_other _ empty_mode (ValWord(n2w 0)) top_key top ltac:(discriminate)).
apply(bind_other _ (strlit "result") (ValWord child) top_key top ltac:(discriminate));exact T. }
assert(Mode':has_word t empty_mode(n2w 0))
by(apply Leave;[discriminate|rewrite U;apply bind_same]).
destruct(Finish sp top frames 0 End Ord (proj1 Arena)
ltac:(rewrite Mem;exact Ch) ltac:(rewrite Mem;exact Own) Top' Mode'
ltac:(right;left;split;[reflexivity|exists child;auto]) (fun a _=>f_equal (fun m=>m a)Mem))
as(Active & Sep & Finish').
apply Finish';[exact Active|exact Sep| |left;split;[reflexivity|exists child;auto]|
apply RecOld;intros a A;rewrite Mem;exact(KeepOld a A)|
intros L _ _ RA;exact(record_above_keep s t(w2n sp)top frames L Chain RA(fun a A _ _ _=>ScratchKeep a A))].
intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
- rewrite Exit;unfold has_word,leave_local,res_var;cbn [set_locals locals].
unfold has_word in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
- apply Leave;[exact Diff|rewrite U].
apply(bind_other _ empty_mode (ValWord(n2w 0)) k w ltac:(congruence)).
apply(bind_other _ (strlit "result") (ValWord child) k w ltac:(congruence)).
exact(EntryWord k w Diff W). }
destruct Post as[(V & Arena & Ord & Ch & Own)|
[(child & V & Fit & Arena & Ord & Ch & Own)|(f & (q & V & NZ & Floor & Room & Arena & Ord & PhysicalFields & Ch) & Owner)]].
- apply(ReturnChild(n2w 0)V);try assumption.
change(32<=w2n next);pose proof(proj1 Ord)as Lower;change(2701131776<=w2n next)in Lower;lia.
- apply(ReturnChild child V);try assumption;lia.
- destruct Fields as[(child & Ans & _)|(frame & record & arr & Ans & Fresh & Extent & Desc & Branch & Frame & SepNew)].
{ rewrite V in Ans;unfold built_record in Ans;discriminate Ans. }
rewrite V in Ans;unfold built_record in Ans;injection Ans as Same;subst record.
pose proof(step_same_frame (memory z) q f frame PhysicalFields Frame)as FrameEq;subst frame.
destruct Owner as(record & Ans & Own & OldOwn).
rewrite V in Ans;unfold built_record in Ans;injection Ans as Same;subst record.
assert(HeapEq:forest_heap=next).
{ unfold heap_ptr_at in Heap;rewrite(proj1 Arena)in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
rewrite V in D.
pose proof(record_decode_tail entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_ & _ & _ & _ & B & _);exact B).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(install_witness_state entry u (ValWord(n2w 1)) q top (w2n fp)(w2n sp)scratchEnd
frames f D T NZ Floor Room Lim Ceiling PhysicalFields Ch Install)
as(Ch' & Top' & Mode' & Slot & G & _).
pose proof(install_branch_owners entry u (ValWord(n2w 1)) q top
(w2n sp)scratchEnd frames f (w2n next) D T NZ Room Lim Ceiling PhysicalFields Own Ch OldOwn Install)
as Own'.
destruct(install_write_address entry u (ValWord(n2w 1)) q top D T Install)as(Link & Kept).
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory t a=memory z a).
{ intros a Fits;rewrite Exit;apply Kept.
intros ->;destruct Ord as(_ & B & A & C & _);lia. }
assert(End:arena_pointers t next fp q).
{ rewrite Exit;change(arena_pointers u next fp q);unfold arena_pointers;rewrite G;exact Arena. }
assert(TopFinal:has_word t top_key q)by exact(Leave top_key q ltac:(discriminate) Top').
assert(MdFinal:has_word t empty_mode(n2w 2))by exact(Leave empty_mode (n2w 2) ltac:(discriminate) Mode').
assert(SlotFinal:has_word t(strlit "slot")(first_slot f))
by exact(Leave (strlit "slot") (first_slot f) ltac:(discriminate) Slot).
destruct(Finish q q (f::frames) 2 End Ord (proj1 Arena)
ltac:(rewrite Exit;exact Ch') ltac:(rewrite Exit;exact Own') TopFinal MdFinal
ltac:(left;split;[reflexivity|discriminate]) KeepNew)as(Old & SepOld & Finish').
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by lia;lia. }
apply Finish'.
+ change(exists a prev,w2n a+16*witness_record_rows f<=w2n next /\
record_descriptor_array t q a(witness_record_rows f)lo hi /\
witness_record_branch t ks more q f /\memory t q=panSem.Word prev /\
active_witness_records t next lo hi ks more prev frames).
exists arr,top;split;[exact Extent|].
split.
* destruct Desc as(A & B);split.
-- rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact A.
--
exact(older_heap_keeps_descriptors z t arr (witness_record_rows f)next lo hi KeepNew Extent B).
* split.
-- destruct f;[exact Logic.I|].
destruct Branch as(br & In & K & Field);exists br;split;[exact In|split;[exact K|]].
rewrite Exit;change(memory u(q+n2w 16)%w=panSem.Word br).
rewrite Kept by(apply Away;lia);exact Field.
-- split;[rewrite Exit;exact Link|exact Old].
+ exists arr,top;split.
* rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact(proj1 Desc).
* split;[rewrite Exit;exact Link|exact(conj SepNew SepOld)].
+ intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
* rewrite Exit;unfold has_word,leave_local,res_var;cbn [set_locals locals].
unfold has_word in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
* apply Leave;[exact Diff|].
exact(install_preserves_word entry u q top f k w OtherTop OtherSlot OtherMode D PhysicalFields
ltac:(pose proof(w2n_lt sp);lia) T (EntryWord k w Diff W) Install).
+ right;split;[reflexivity|exists f;exact(conj eq_refl(conj Fresh SlotFinal))].
+ assert(LinkT:memory t q=panSem.Word top)by(rewrite Exit;exact Link).
cbn[record_paths];split.
* intros ->.
destruct(RecZ q V PhysicalFields)as(key & len & K64 & K72 & Sl & Dj & _).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dw & _ & Bw & _);destruct(evaluate_invariants _ _ _ _ Call)as(Dc & _ & Bc & _).
pose proof Ord as(_ & _ & _ & _ & _ & NAl & _).
destruct(slice_survives z t next next key len more ks more ks NAl(N.le_refl _)ltac:(rewrite Dw,Dc;reflexivity)
ltac:(rewrite Bw,Bc;reflexivity)KeepNew(fun n I=>or_introl I)(fun n I=>eq_refl)Sl Dj)as(Sl' & Dj').
exists key,len;split;[|split;[|exact(conj Sl' Dj')]];rewrite Exit;cbn[leave_local set_locals memory];
rewrite Kept by(apply Away;lia);[exact K64|exact K72].
* rewrite LinkT;cbn[theWord];apply RecOld;intros a A;rewrite KeepNew by lia;exact(KeepOld a A).
+ intros L LeL Ab RA.
assert(LinkT:memory t q=panSem.Word top)by(rewrite Exit;exact Link).
cbn[record_above];split.
* intros -> kx lx Kx Lx ax Ax.
destruct(RecZ q V PhysicalFields)as(key & len & K64 & K72 & _ & _ & Up).
rewrite Exit in Kx,Lx;cbn[leave_local set_locals memory]in Kx,Lx;rewrite Kept in Kx,Lx by(apply Away;lia).
assert(E1:panSem.Word kx=panSem.Word key)by(rewrite <-Kx,<-K64;reflexivity);injection E1 as ->.
assert(E2:panSem.Word lx=panSem.Word len)by(rewrite <-Lx,<-K72;reflexivity);injection E2 as ->.
pose proof(Up ax Ax);lia.
* rewrite LinkT;cbn[theWord];exact(record_above_keep s t(w2n sp)top frames L Chain RA(fun a A _ _ _=>ScratchKeep a A)).
Qed.
End Qz127c.

Module Qz127d.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qzc46 Qzc4c Qzc5a Qzc3f Qzc4f Qzc3e Qzc50 Qzc14 Qzc3d Qzb9 Qz131 Qz5d Qz5e Qz61 Qz5c Qz5f Qz4b Qz62 Qz88 Qzae Qz162 Qz8d4 Qz89a Qz1 Qz3e Qz159 Qz17 Qz366 Qz60 Qz1b.

Import Qz1262 Qz90e Qz908.
Open Scope N_scope.


Import Qzc5b Qz1258 Qz1261 Qz1275 Qz1278 Qz125e Qz1274 Qz1248 Qzb55 Qzb3 Qz8b Qz360.
Import Qzc46 Qzc4c Qzc5a Qzc3f Qzc4f Qzc3e Qzc50 Qzc14 Qzc3d Qzb9 Qz131 Qz5d Qz5e Qz61 Qz5c Qz5f Qz4b Qz62 Qz88 Qzae Qz162 Qz8d4 Qz89a Qz1 Qz3e Qz159 Qz17 Qz366 Qz60 Qz1b.
Import Ast.
Import Qz5d Qz131 Qz5c Qzc3f Qz5f Qz4b Qz5e Qz61 Qzc50 Qzc14 Qzc3e Qzc3d Qz8d4 Qz89a Qz3 Qz1 Qz162 Qz17 Qz18 Qz1b Qz3c Qz71 Qzae Qz49.
Import Qzc5b Qzc5c Qzb9 Qz1258 Qz1279 Qz1248.
Import Qz127a Qz127c Qz1263 Qz125d Qz909 Qz1278.
Open Scope N_scope.
Local Opaque evaluate.
Definition witness_building_p {F}(s:state 64 F) db arr end_db n lo hi fp(L:N):Prop:=
exists hp sp top frames mode kinds live,
witness_assembly s db arr end_db n lo hi fp hp sp top frames mode kinds live /\asm_extras s top frames mode live kinds hi /\
separated_graph_paths s(w2n hp)live kinds /\record_paths s top frames(w2n hp)live kinds /\
L<=w2n hp /\path_cells_above s L live kinds /\record_above s top frames L.
Definition witness_built_p {F}(s:state 64 F)(end_db fp:word 64)lo hi(L:N):Prop:=
exists hp sp kinds live root,
arena_pointers s hp fp sp /\ordered_arenas hp fp sp /\
witness_forest s hp lo hi kinds live /\
witness_range_separated 0 (w2n end_db)kinds live /\
has_word s go_key(n2w 0) /\has_word s(strlit "result")root /\live_child live root /\decoded_extras s live kinds /\
separated_graph_paths s(w2n hp)live kinds /\path_cells_above s L live kinds.
Local Lemma witness_database_rows_fit {F}(s:state 64 F) db arr n lo hi end_db:
protected_witness_database s db arr n lo hi end_db ->w2n arr+16*n<=w2n end_db.
Proof. intros(_ & _ & _ & _ & _ & _ & _ & Fit & _);exact Fit. Qed.

Lemma record_paths_same {F}(s t:state 64 F) top frames floor live kinds:floor<dimword 64 ->
memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->
record_paths s top frames floor live kinds ->record_paths t top frames floor live kinds.
Proof.
intros Cap Mem D Be;revert top;induction frames as[|f rest IH];intros top RP;[exact Logic.I|].
destruct RP as(Head & RR);cbn[record_paths];rewrite Mem;split;[|exact(IH _ RR)].
intros E;destruct(Head E)as(key & len & P & L & Sl & Dj);exists key,len;split;[exact P|split;[exact L|split;[|exact Dj]]].
apply(slice_writes s t key len floor live kinds Cap D Be);[intros a Ch;exfalso;apply Ch;rewrite Mem;reflexivity|exact Sl|exact Dj].
Qed.
Theorem witness_assembly_step_p {F}(s t:state 64 F) db arr end_db n lo hi fp Lf:
witness_building_p s db arr end_db n lo hi fp Lf ->hi<=heapEnd ->sourceBase<=w2n end_db ->
evaluate(snd witness_loop,s)=(None,t) ->
witness_building_p t db arr end_db n lo hi fp Lf \/witness_built_p t end_db fp lo hi Lf.
Proof.
intros(hp & sp & top & frames & mode & kinds & live &
[M Arena Ord Top Mode Go DbWord Chain Forest Records Ranges Db DbRange End Cap Payload] & Asm & Paths & RecP & LeL & CA & RA) HiE Base Run.
pose proof Ord as(_ & _ & _ & _ & _ & HAl & _).
destruct(evaluate_invariants _ _ _ _ Run)as(DomR & _ & BeR & _).
assert(NZ:forall q,live q ->q<>n2w 0).
{ intros q L Z;subst q;destruct(DbRange _ L)as[X|X];[pose proof(trie_minimum_block(kinds(n2w 0)));lia|
change(w2n(n2w 0:word 64))with 0 in X;change sourceBase with 2701131776 in Base;lia]. }
pose proof(record_brs_live s hp lo hi kinds live top frames Records)as BrsLive.
assert(Fresh:forall c,w2n hp<=w2n c ->~List.In c(record_brs(memory s)top frames)).
{ intros c C I;pose proof(BrsLive c I)as L;pose proof(proj1(proj1 Forest)c L);pose proof(trie_minimum_block(kinds c));lia. }
pose proof Asm as(X & RecS & DupS & ResS).
assert(Map:mapped t)by exact(mapped_preserved _ _ _ _ Run M).
assert(DbFit:w2n arr+16*n<=w2n hp)
by(pose proof(witness_database_rows_fit _ _ _ _ _ _ _ Db);lia).
assert(Owned:owned_witness_database s db arr n lo hi).
{ apply(protected_witness_database_owned _ _ _ _ _ _ _ Db).
exists hp;split;[exact(proj1 Arena)|split;[exact End|exact(proj1(proj2 Ord))]]. }
assert(KeepDb:old_heap_words s t hp ->protected_witness_database t db arr n lo hi end_db).
{ intros Kept;destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(protected_witness_database_keeps s t db arr n lo hi end_db Db Dom Endian).
intros a Below;apply Kept;lia. }
destruct Payload as[(-> & child & Result & Live)|[(-> & p & length & P & N & Lo & Hi)|(-> & frame & rest & -> & Slot)]].
- destruct frames as[|frame rest].
+ change(top=n2w 0)in Chain;subst top.
rewrite(empty_witness_body s Mode Top)in Run.
destruct(assignment_state _ _ _ _ Run)as(value & [= <-] & ->).
right;exists hp,sp,kinds,live,child.
split;[exact Arena|split;[exact Ord|split;[exact Forest|split;[exact DbRange|split;[apply bind_same|]]]]].
split;[exact(bind_other _ go_key(ValWord(n2w 0))(strlit "result")child ltac:(discriminate)Result)|split;[exact Live|split;[exact X|split;[exact Paths|exact CA]]]].
+ destruct(resume_iteration_paths s t hp fp sp top child db arr end_db n lo hi frame rest kinds live
M Arena Ord Top Mode Result Live DbWord Go Chain Forest Records Ranges Db DbRange Cap End Asm NZ HiE Paths RecP Run)
as(next & parent & frames & mode & ks & more & Rise & P & O & T & Md & D & G & Ch & Trees &
Rs & S & Database & Sep & Choice & XT & PT & RT & CT).
left;exists next,sp,parent,frames,mode,ks,more.
split;[|assert(LeN:Lf<=w2n next)by lia;destruct(CT Lf LeL CA RA)as(CA' & RA');exact(conj XT(conj PT(conj RT(conj LeN(conj CA' RA')))))].
constructor;try assumption;try lia.
destruct Choice as[Stop|Next];[now left|right;now right].
- assert(Config:witness_configuration s hp fp sp top frames 1).
{ split;[exact M|split;[exact Arena|split;[exact Ord|split;[exact Top|split;[exact Mode|split;[exact Chain|]]]]]].
split;[exact(active_records_have_branch_owners s hp lo hi kinds live top frames Records(proj1 Forest))|].
right;right;reflexivity. }
destruct(decode_iteration_records s t hp fp sp db arr top p length n lo hi frames kinds live
Config Owned DbFit Records Ranges Forest X Paths RecP DbWord P N Lo Hi Cap Run)
as(next & scratch & parent & frames' & mode & ks & more & Rise &
(_ & Ptr & Ord' & T & Md & Ch & _ & _) & _ & Rs & S & Trees & Added & Old & Same & Locals & Choice & XT & PT & RT & CT).
destruct(decode_iteration_new s t hp fp sp db top p length lo hi frames Config DbWord P N Lo Hi Cap Run)as(New0 & New2).
destruct(decode_iteration_slice s t hp fp sp top frames M Arena Ord Top Mode Chain
(active_records_have_branch_owners s hp lo hi kinds live top frames Records(proj1 Forest))Run)as(Above & _).
pose proof(chain_cells_from_frame(memory s)(memory t)(w2n sp)top frames Chain(fun a A _ _ _=>Above a A))as Cells.
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecT & BrsEq).
left;exists next,scratch,parent,frames',mode,ks,more.
split.
2:{ split;[|assert(LeN:Lf<=w2n next)by lia;destruct(CT Lf LeL CA RA)as(CA' & RA');exact(conj PT(conj RT(conj LeN(conj CA' RA'))))].
split;[exact XT|].
destruct Choice as[(-> & child & Child & _)|(-> & f & -> & Shape & _)].
- assert(parent=top)as ->.
{ destruct(decode_iteration_slice s t hp fp sp top frames M Arena Ord Top Mode Chain
(active_records_have_branch_owners s hp lo hi kinds live top frames Records(proj1 Forest))Run)as(_ & [(_ & Tt)|(q & Tq & M2 & _)]).
- unfold has_word in T,Tt;rewrite Tt in T;injection T as <-;reflexivity.
- unfold has_word in Md,M2;rewrite Md in M2;injection M2 as M2;discriminate M2. }
assert(frames'=frames)as ->.
{ apply(witness_chain_unique(memory t)(w2n scratch)(w2n sp)scratchEnd top);[exact Ch|].
apply(witness_chain_protected frames(memory s)(memory t)(w2n sp)(w2n sp)scratchEnd top(N.le_refl _)ltac:(vm_compute;discriminate));[|exact Chain].
intros a(A & _);exact(Above a A). }
split;[exact RecT|split;[rewrite BrsEq;exact DupS|]].
intros _ r R;destruct(New0 r Md R)as[Z|Hi'];[now left|right;rewrite BrsEq;exact(Fresh r Hi')].
- destruct(New2 parent T Md)as(L56 & B16).
destruct(decode_iteration_slice s t hp fp sp top frames M Arena Ord Top Mode Chain
(active_records_have_branch_owners s hp lo hi kinds live top frames Records(proj1 Forest))Run)as(_ & [(M0 & _)|(q & Tq & M2 & Lq & Room & _)]).
{ unfold has_word in Md,M0;rewrite Md in M0;injection M0 as M0;discriminate M0. }
assert(q=parent)as ->by(unfold has_word in T,Tq;rewrite T in Tq;injection Tq as ->;reflexivity).
split;[split;[exists length;split;[exact L56|lia]|rewrite Lq;exact RecT]|].
split;[|intro E;discriminate E].
cbn[record_brs];rewrite Lq;cbn[theWord];rewrite BrsEq.
destruct Shape as[->| ->];[exact DupS|].
pose proof Ch as(_ & _ & _ & (_ & T8 & _) & _).
destruct(memory t(parent+n2w 16)%w)as[br]eqn:B;cbn[theWord app].
apply NoDup_cons;[exact(Fresh br(B16 T8 br eq_refl))|exact DupS]. }
constructor;try assumption;try lia.
+ exact(Locals go_key (n2w 1) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Go).
+ exact(Locals (strlit "db") db ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) DbWord).
+ exact(KeepDb Old).
+ exact(witness_range_survives_allocation 0 (w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+ destruct Choice as[Child|(-> & f & Frames & Shape & Slot)];[now left|right;right].
split;[reflexivity|exists f,frames;split;[exact Frames|]].
destruct Shape as[->| ->];exact Slot.
- destruct(resolve_iteration_paths s t hp fp sp db arr top n lo hi frame rest kinds live
M Arena Ord Owned DbFit Chain Records Ranges Forest X Paths Top Mode DbWord Slot Run)
as(next & ks & more & descends & Rise & P & O & T & Md & Ch & Rs & S & _ & Trees &
NewPayload & Added & Old & Same & DbWord' & Go' & XT & PT & CT).
destruct(resolve_iteration_new s t hp fp sp db arr top n lo hi frame rest kinds live
M Arena Ord Owned DbFit Chain Records Ranges Forest Top Mode DbWord Slot Run)as(KeepR & New0).
pose proof(chain_cells_from_frame(memory s)(memory t)(w2n sp)top(frame::rest)Chain(fun a A _ _ N80=>KeepR a A N80))as Cells.
destruct(chain_cells_records _ _ _ _ hi Cells RecS)as(RecT & BrsEq).
left;exists next,sp,top,(frame::rest),(resolve_mode descends),ks,more.
split.
2:{ split;[|split;[exact PT|]].
2:{ split;[apply(record_paths_survive s t hp next(w2n sp)top(frame::rest)live kinds more ks Chain RecP HAl Rise DomR BeR Old Added Same);
intros a A _ _ N80;exact(KeepR a A N80)|].
split;[lia|split;[exact(CT Lf CA)|exact(record_above_keep s t(w2n sp)top(frame::rest)Lf Chain RA(fun a A _ _ N80=>KeepR a A N80))]]. }
split;[exact XT|split;[exact RecT|split;[rewrite BrsEq;exact DupS|]]].
intros Z r R;destruct(New0 r ltac:(rewrite <-Z;exact Md) R)as[Zr|Hi'];[now left|right;rewrite BrsEq;exact(Fresh r Hi')]. }
constructor;try assumption;try lia.
+ exact(Go' _ Go).
+ exact(KeepDb Old).
+ exact(witness_range_survives_allocation 0 (w2n end_db)(w2n hp)kinds live ks more DbRange End Added Same).
+ destruct descends.
* right;left;exact(conj eq_refl NewPayload).
* left;exact(conj eq_refl NewPayload).
Qed.
Lemma record_above_same {F}(s t:state 64 F) top frames L:memory t=memory s ->record_above s top frames L ->record_above t top frames L.
Proof.
intros Mem;revert top;induction frames as[|f rest IH];intros top RA;[exact Logic.I|].
destruct RA as(H & R);cbn[record_above];rewrite Mem;split;[exact H|exact(IH _ R)].
Qed.
Lemma witness_assembly_after_tick_p {F}(s:state 64 F)db arr end_db n lo hi fp L:
witness_building_p s db arr end_db n lo hi fp L ->
witness_building_p (dec_clock s) db arr end_db n lo hi fp L.
Proof.
intros(hp & sp & top & frames & mode & kinds & live & Inv & Asm & Paths & RecP & Tail).
exists hp,sp,top,frames,mode,kinds,live.
destruct Tail as(LeL & CA & RA).
split;[|exact(conj Asm(conj Paths(conj(record_paths_same s(dec_clock s)top frames(w2n hp)live kinds(w2n_lt hp)eq_refl eq_refl eq_refl RecP)(conj LeL(conj CA(record_above_same s(dec_clock s)top frames L eq_refl RA))))))].
destruct Inv as[M A O T Mode Go D C Trees Records Sep Db Range End Cap Payload].
constructor;try assumption.
- apply(preserve_active_witness_records s (dec_clock s) hp hp lo hi kinds live kinds live
top frames Records);[reflexivity|intros node In;auto|intros;reflexivity|intros;reflexivity].
Qed.
Theorem witness_loop_builds_p {F}(s t:state 64 F)db arr end_db n lo hi fp L:
witness_building_p s db arr end_db n lo hi fp L ->hi<=heapEnd ->sourceBase<=w2n end_db ->
evaluate(witness_scan,s)=(None,t) ->
witness_built_p t end_db fp lo hi L.
Proof.
remember(clock s)as ticks eqn:Tick;revert s t Tick.
induction ticks as[ticks IH]using(well_founded_induction N.lt_wf_0).
intros s t Clock Build HiE Base Run.
pose proof Build as (_ & _ & _ & _ & _ & _ & _ & [_ _ _ _ _ Go _ _ _ _ _ _ _ _ _ _] & _).
unfold witness_scan in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
assert(Guard:eval s(fst witness_loop)=Some(ValWord(n2w 1))).
{ change(eval s(Cmp asm.NotEqual(Var Local go_key)(Const(n2w 0)))=Some(ValWord(n2w 1))).
cbn [eval];rewrite Go;reflexivity. }
rewrite Guard in Run;cbn [ValWord]in Run.
assert(Yes:negb(bool_decide((n2w 1:word 64)=n2w 0))=true)by reflexivity.
rewrite Yes in Run.
destruct(clock s=?0)eqn:ClockZero;[discriminate Run|].
apply N.eqb_neq in ClockZero.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(snd witness_loop,dec_clock s))as[[exit|]u]eqn:Body.
- pose proof(witness_ordinary _ _ _ Body)as Ordinary.
destruct exit;try contradiction;discriminate Run.
- destruct(witness_assembly_step_p (dec_clock s)u db arr end_db n lo hi fp L
(witness_assembly_after_tick_p _ _ _ _ _ _ _ _ _ Build)HiE Base Body)as[Next|Finished].
+ pose proof(evaluate_clock _ _ _ _ Body)as Used.
cbn [dec_clock set_clock clock]in Used.
exact(IH(clock u)ltac:(lia)u t eq_refl Next HiE Base Run).
+ destruct Finished as(hp & sp & ks & more & root & Arena & Ord & Forest & Sep & Stop & R & Live & XT & PT & CA).
change(evaluate(witness_scan,u)=(None,t))in Run.
rewrite(stopped_witness u Stop)in Run;injection Run as <-.
exists hp,sp,ks,more,root;exact(conj Arena(conj Ord(conj Forest(conj Sep(conj Stop(conj R(conj Live(conj XT(conj PT CA))))))))).
Qed.
Definition returns_witness_forest_p {F}(s:state 64 F) program (initial fp:word 64) lo hi:Prop:=
forall ret t,evaluate(program,s)=(Some(panSem.Return ret),t) ->
exists hp sp kinds live root,
ret=ValWord root /\arena_pointers t hp fp sp /\ordered_arenas hp fp sp /\
witness_forest t hp lo hi kinds live /\witness_range_separated 0 (w2n initial)kinds live /\live_child live root /\
decoded_extras t live kinds /\separated_graph_paths t(w2n hp)live kinds /\path_cells_above t(w2n initial)live kinds.

Local Lemma witness_forest_declarations_p {F} p (s:state 64 F) initial fp lo hi:
after_declarations s p (fun u=>returns_witness_forest_p u (drop_declarations p) initial fp lo hi) ->
returns_witness_forest_p s p initial fp lo hi.
Proof.
revert p s;fix IH 1;intros p s;destruct p;try exact(fun H=>H).
cbn [after_declarations drop_declarations].
intros H ret t Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(arg & u & V & Eval & ->).
exact(IH p _ (H _ V) ret u Eval).
Qed.

Theorem witness_body_paths {F}(s:state 64 F)
(hp fp sp db arr input size:word 64)n lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
owned_witness_database s db arr n lo hi ->w2n arr+16*n<=w2n hp ->
has_word s(strlit "db")db ->
has_word s(strlit "p")input ->has_word s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
returns_witness_forest_p s (function_body guestFn__decode_witness_node_body) hp fp lo hi.
Proof.
intros M Arena Order Db Extent DB P N Low High Cap.
apply witness_forest_declarations_p.
change(drop_declarations(function_body guestFn__decode_witness_node_body))with
(Seq witness_scan(panLang.Return(Var Local(strlit "result")))).
unfold returns_witness_forest_p.
cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp PV curn NV mode [= <-] slot [= <-] go [= <-].
cbn [eval set_var set_locals locals]in PV,NV.
rewrite !FLOOKUP_UPDATE,P in PV;injection PV as <-.
rewrite !FLOOKUP_UPDATE,N in NV;injection NV as <-.
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set(entry:=st) end.
assert(T:has_word entry top_key(n2w 0)).
{ unfold entry,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mode:has_word entry empty_mode(n2w 1)).
{ unfold entry,has_word,empty_mode;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Build:witness_building_p entry db arr hp n lo hi fp(w2n hp)).
{ exists hp,sp,(n2w 0),[],1,(fun _=>hashed_block),(fun _=>False).
split.
2:{ split;[split;[split;[intros q []|intros q []]|split;[exact Logic.I|split;[constructor|intro E;discriminate E]]]|split;[intros q []|split;[exact Logic.I|split;[lia|split;[intros q []|exact Logic.I]]]]]. }
constructor.
- exact M.
- exact Arena.
- exact Order.
- exact T.
- exact Mode.
- reflexivity.
- unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact DB.
- reflexivity.
- split.
+ split;[intros node []|intros a b []].
+ split;[intros node []|intros node off []].
- exact Logic.I.
- exact Logic.I.
- apply(protected_witness_database_keeps s entry db arr n lo hi hp
(protect_existing_witness_database s db arr n lo hi hp Db (proj1 Arena)Extent));reflexivity.
- intros node [].
- reflexivity.
- exact Cap.
- right;left;split;[reflexivity|exists input,size].
unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
exact(conj eq_refl(conj eq_refl(conj Low High))). }
intros ret t Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(witness_scan,entry))as[[res|]u]eqn:Loop.
- injection Run as Eq _;subst res.
assert(Rank:witness_ranked entry(decoder_rank(w2n sp-w2n fp)[]1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact Arena|split;[exact Order|]]].
split;[exact T|split;[exact Mode|split;[reflexivity|split;[exact Logic.I|right;right;reflexivity]]]]. }
assert(Frame:ordered_at_frame entry fp)by(exists hp,sp;split;assumption).
destruct(witness_scan_frame _ entry fp Rank Frame _ _ Loop Logic.I)as(Bad & _);discriminate Bad.
- destruct(witness_loop_builds_p entry u db arr hp n lo hi fp(w2n hp)Build
ltac:(destruct Order as(_ & HC & _);change heapEnd with 33806089704;change scratchStart with 2952790016 in HC;lia)(proj1 Order)Loop)
as(next & scratch & kinds & live & root & Pointers & ArenaOrder & Forest & Sep & _ & Result & Live & XT & PT & CA).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval]in Run;rewrite Result in Run.
destruct(_<=?_)in Run;[injection Run as <- <-|discriminate Run].
exists next,scratch,kinds,live,root;exact(conj eq_refl(conj Pointers(conj ArenaOrder(conj Forest(conj Sep(conj Live(conj XT(conj PT CA)))))))).
Qed.
End Qz127d.

Module Qz127e.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc44 Qzc3f Qzc4d Qz37b Qz61 Qz5f Qz4b Qz46 Qz4d Qz4c Qz162 Qz49 Qz63 Qz1 Qz3 Qz5 Qz1b Qz3c Qz159 Qz2a0 Qz684 Qz7e Qz50 Qz14f Qz17e Qza4 Qz8d4 Qz89a Qzc01 Qz39b Qz40a Qzc34.
Import panSem.
Import Qzc44 Qzc5d Qz5f Qz4b Qzc03 Qzc14 Qzc48 Qz97 Qzc3f Qz8d4 Qz89a Qzc01 Qz39b Qzc3e Qz17 Qz3 Qz1 Qz40a Qz9ad Qz162.
Import Qzc5e Qzc5f Qz1272 Qz1248 Qz1261 Qz1035 Qz427 Qz40c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Definition root_hash_copy:prog 64:=
Call(Some(None,None))(strlit "memcpy")
[Var Local(strlit "h");Var Local(strlit "root_hash");Const(n2w 32)].

Local Definition root_hash_bind:prog 64:=
DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]
(Seq root_hash_copy
(Store(increment(strlit "nd")(n2w 24))(Var Local(strlit "h")))).

Local Definition root_hash_guard:exp 64:=
Cmp NotEqual(Var Local(strlit "nd"))(Const(n2w 0)).

Local Lemma witness_suffix_shape:
witness_hash_suffix=Seq(If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd"))).
Proof. reflexivity. Qed.
Local Lemma witness_hash_copy_frame {F}(s t:state 64 F) dst src:
code s=guest_table ->has_word s(strlit "h")dst ->has_word s(strlit "root_hash")src ->
w2n dst+32<=dimword 64 ->evaluate(root_hash_copy,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) 32.
Proof.
intros C D H Space Run.
destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & rv & z & (args & A & L & _) & Call & Frame & Locals).
cbn [extra.OPT_MMAP eval]in A;rewrite D,H in A;injection A as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup)in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Destination:has_word callee(strlit "dst")dst).
{ change(FLOOKUP(FEMPTY |+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "dst")=Some(ValWord dst)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Count:has_word callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY |+ (strlit "dst",ValWord dst) |+ (strlit "src",ValWord src) |+
(strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Fits:32+32<dimword 64)by(change(64<18446744073709551616);lia).
pose proof(copied_range callee z dst 32 rv Destination Count Fits Space Call)as Keep.
split;[exact Locals|split].
- change(globals(state_frame t)=globals(state_frame callee));rewrite Frame.
exact(memcpy_globals callee z _ C Call).
- intros a Away;change(memory(state_frame t)a=memory s a);rewrite Frame;exact(Keep a Away).
Qed.
Theorem root_hash_suffix_extras {F}(s t:state 64 F) (hp node hash:word 64) lo hi kinds live ret:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->
has_word s(strlit "nd")node ->has_word s(strlit "root_hash")hash ->
live_child live node ->witness_forest s hp lo hi kinds live ->decoded_extras s live kinds ->
evaluate(witness_hash_suffix,s)=(Some(panSem.Return ret),t) ->
decoded_extras t live kinds.
Proof.
intros C Hp Limit Nd Hash Live Forest XS Run.
rewrite witness_suffix_shape in Run.
destruct(returning_sequence (If root_hash_guard root_hash_bind Skip)
(panLang.Return(Var Local(strlit "nd"))) s t ret eq_refl Run)as(u & Cache & Return).
assert(G:eval s root_hash_guard=Some(ValWord(if bool_decide(node=n2w 0)then n2w 0 else n2w 1))).
{ unfold root_hash_guard;cbn [eval];rewrite Nd;cbn [ValWord word_cmp].
destruct(bool_decide(node=n2w 0));reflexivity. }
destruct(bool_decide(node=n2w 0))eqn:IsZero.
- rewrite take_false in Cache by exact G.
rewrite(evaluate_eqn Skip)in Cache;injection Cache as <-.
destruct(returned_cached_local s t (strlit "nd")node ret Nd Return)as(-> & ->).
exact XS.
- rewrite take_true in Cache by exact G.
assert(In:live node).
{ destruct Live as[Eq|In];[|exact In].
apply(proj2(bool_decide_spec _))in Eq;congruence. }
destruct(normal_bind _ _ _ _ _ _ _ Cache)as(args & b & ls & rt & v & z & finish & A & L & Alloc & Tail & ->).
injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(callee:=st)in * end.
assert(Bytes:has_word callee(strlit "n")(n2w 32)).
{ change(FLOOKUP(FEMPTY |+ (strlit "n",ValWord(n2w 32:word 64)))(strlit "n")=Some(ValWord(n2w 32))).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(heap_alloc_return callee z (n2w 32)v C Bytes Alloc)as(allocated & Old & Room & Top & -> & Mem & Global).
change(heap_ptr_at s allocated)in Old;unfold heap_ptr_at in Old,Hp;rewrite Hp in Old;injection Old as Eq;subst allocated.
specialize(Room Limit);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt(heap_next hp(n2w 32)))as WordLimit.
set(entry:=set_var (strlit "h")(ValWord hp)(set_locals(locals s)z))in Tail.
assert(H:has_word entry(strlit "h")hp)by apply bind_same.
assert(Hs:has_word entry(strlit "root_hash")hash)
by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hash).
assert(Node:has_word entry(strlit "nd")node)
by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(Cs:code entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
destruct(seq_done _ _ _ _ Tail)as(copied & Copy & Put).
destruct(witness_hash_copy_frame entry copied hp hash Cs H Hs ltac:(lia)Copy)as(Loc & CopyG & Keep).
assert(Nc:has_word copied(strlit "nd")node)by(unfold has_word;rewrite Loc;exact Node).
assert(Who:has_word copied(strlit "h")hp)by(unfold has_word;rewrite Loc;exact H).
destruct(stored_word copied finish _ (Var Local(strlit "h")) _ hp
(increment_eval copied _ _ (n2w 24)Nc) Who Put)as(_ & _ & Write).
unfold increment in Write.
destruct(store_keeps_bindings _ _ _ _ Put)as(Same & StoreG).
assert(Ret:has_word(leave_local s finish(strlit "h"))(strlit "nd")node).
{ apply leave_word;[discriminate|unfold has_word;rewrite Same;exact Nc]. }
destruct(returned_cached_local _ t (strlit "nd")node ret Ret Return)as(-> & ->).
destruct Forest as(Layout & Graph & Values).
assert(OldHeap:forall a,w2n a+8<=w2n hp ->memory copied a=memory s a).
{ intros a Below;rewrite Keep;[change(memory z a=memory s a);rewrite Mem;reflexivity|now left]. }
pose proof(decoded_extras_old s copied hp live kinds Layout XS OldHeap)as Xc.
apply(extras_hash_writes copied finish hp live kinds Layout Xc).
intros a Changed;exists node;split;[exact In|].
destruct(decide(a=(node+n2w 24)%w))as[E|E];[exact E|exfalso;apply Changed;apply Write;exact E].
Qed.
End Qz127e.

Module Qz127f.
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
Import Qz7f Qz1a3.
Import Qz5 Qz3 Qz1 Qz2a0 Qz17 Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz63 Qz2a6 Qz46 Qz195 Qz60.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qzdb Qz29f Qz3d Qz7 Qz1b Qz4b.
Import Qzb32 Qz7f9 Qz465 Qz3e.
Import Qzb81 Qzb6d Qzb61 Qzb6c Qzb58 Qzb7f Qz77 Qz3c8 Qz921 Qz8d4 Qz400 Qz5f Qz162 Qzb42 Qz42a Qz3c Qz3cc Qz3f1 Qz37e Qz61 Qz3f6 Qz3f5.
Import Parameters.
Import Qzb70 Qzb75 Qzb77 Qzb7a Qzb6d Qzb80 Qzb7b Qzb7f Qzb6c Qzb61 Qz921 Qzb58 Qz3c8 Qz37e Qz5f Qz358 Qz3cb Qz8d4 Qz400 Qzb42 Qzb7d Qz3c6 Qz3cc Qz191 Qz61.
Import alignment.
Import Qzb7b Qzb7f Qz620 Qz61f.
Import Qz3f5.
Import Qzb5a Qz3c9.
Import Qzb73 Qzb74 Qzb6f Qzb6d Qz5f Qzb72 Qz4a.
Import Qzb47 Qzb43 Qz40a Qz43b.
Import Qzb76 Qzb6c Qzb42 Qz61.
Import Qzb68 Qzb69 Qzb6a Qzb5e Qz89f Qz623 Qz3ce Qz2a5 ProtectedGlobal.
Import Qzb67 Qz619.
Import Qzb59 Qzb33 Qzb55 Qz8d5 Qz87c Qz895 Qz908 Qz909 Qz90e Qz6be Qz6bc Qz54c.
Import Qz18 Qz358 Qzb7e Qzb79 Qz3cc Qz3c8 Qz37e.
Import Qzb7c Qz2 Qz387.
Import Qz684.
Import Qzb7d Qz3c Qz305.
Import Qzb78 Qz77 Qz3cb Qz191 Qz427 Qz40c Qz89a Qz39b Qz3f1 Qz3c5.
Import Qzb5f Qzb61 Qzb5d Qzb6b Qzb58 Qz42a Qz921 Qz8d4 Qz162 Qz400 Qz3f2.
Import Qz869.
Import finite_map alist.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz881 Qz883 Qz62b.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz31c Qz31f.
Import Qz887 Qz885 Qz88b Qz9a.
Import Qz892 Qz894 Qz893 Qz400 Qz39b Qz3fc Qz3fa Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz3c5 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz86b Qz4be Qz6be Qzba.
Import Qz8af Qz4d.
Import Qz320 Qz2f4 Qz46b Qzc Qz34f Qz8a5.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c1.
Import Qz8c6 Qz8c5 Qz23b Qz3ab.
Import Qz8c8 Qz8c9 Qz8c4 Qz8c7 Qz8bd.
Import Qz9ed Qza22 Qza20 Qz436 Qz681 Qz183 Qz7f Qz17 Qz196 Qz7 Qz437 Qz3ac Qzdb Qz6b0 Qz22 Qz2ff Qz6af.
Import SourceSemantics.
Import Qz3fa Qza07 Qz89e Qza13 Qz17e Qz3ac Qza10 Qz29e Qz356 Qz72 Qz2a0 Qz49 Qz93.

Import Qz40d Qz407 Qz427 Qzb42.
Import Qz50e Qz3c8 Qz3f6.
Import Qzb47 Qzb46 Qz61e Qz8c.
Import Qzb5d Qzb5e Qz620 Qz61f Qz921 Qz909.
Import Qzb67 Qzb55 Qzb33 Qzb59 Qz8d4 Qz39b Qz42a Qz619 Qz400 Qz3f2 Qz162.
Import panSem.
Import asm.
Import Qzc21 Qzb78 Qz346 Qz684 Qz2f9.
Import Qzb58 Qz42a Qz61f Qz3f3 Qz921 Qz162 Qz5f Qz400 Qz427 Qz3f7 Qz425 Qz89f.
Import Qzb82 Qzb81 Qzb80 Qzb7b Qzb74 Qzb75 Qzb76 Qzb77 Qzb6b Qzb69 Qzb5a Qzb7f Qzb7d Qzb7c Qzb7e Qzb79 Qzb6c Qzb47 Qzb5d Qzb46 Qzb5f Qzb6a Qz102b Qzb61 Qz1033 Qzc3f Qzc3e.
Import Qza4 Qz3b1 Qz3b5 Qza17 Qz3ac Qz3ab Qz2a6.
Import Qzb29 Qzb28 Qzb31 Qzb2d Qzb30 Qz436 Qz7.
Import Qzb33 Qz8d4 Qz39b Qz40c.
Import Qz3 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d.
Import Qz15d Qz4b Qz63 Qz5 Qz64 Qz15c.
Import Qzd7 Qz241 Qze6 Qz49 Qz1 Qz191 Qz1a2 Qz19b Qz195 Qz7e Qz243.
Import Qz3c Qz60 Qz1b Qz2a0.
Import Qz38d Qz38e Qz12 Qz38c Qz46 Qz17 Qz321 Qz51 Qz52 Qz58 Qz96 Qz72 Qz1c8.
Import Qz29f Qz3d Qzdb Qz131.
Import Parameters SourceSemantics.

Import Qz387 Qz18d Qz18c Qz31 Qz194 Qz390 Qz2a5 ProtectedGlobal.
Import Qz393.
Import Qz395 Qz391 Qz64 Qz4d Qz396.
Import Qza5 Qza6 Qz65 Qz66 Qz6f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1c7.
Import Qz3a8.
Import Qz3ab Qz3a9 Qza4 Qz384.
Import Qz3ae Qz3ad.
Import Qz148 Qz10c.
Import Qz14f Qz17e.
Import Qz3b0 Qz3d2.
Import Qz3d7 Qz3d4 Qz3d5 Qz3d6.
Import Qz3da.
Import Qz3db Qz3d9 Qz3dc.
Import Qz3dd.
Import Qz3de Qz3ba.
Import Qz3df.
Import Qz3e0 Qz3e2 Qz3e1.
Import Qz3e3.
Import Qz3b7 Qz3bb Qz3d8.
Import Qz3be.
Import Qz3c2 Qz3e5 Qz3e6.
Import Qz3e7 Qz3bf Qz3c1 Qz3c4.
Import Qz3e8.
Import Qz3e9 Qz3ea Qz3eb.
Import Qz3ee Qz3f3.
Import Qz3f1 Qz9a Qz3f4 Qz3f6 Qz3cb Qz3c8 Qz3cc.
Import Qz3e4 Qz3b8 Qz3cd Qz3ec.
Import Qz3f7 Qz425 Qz429 Qz426 Qz423.
Import Qz412 Qz41a Qz422 Qz3bd.
Import Qz61a Qz61d Qz402 Qz407 Qz408 Qz40d.
Import Qz61e Qz620 Qz61f Qz357 Qz356.
Import Qz4a Qz71 Qz3ce Qz3c9 Qz3f5 Qz358 Qz94 Qz77 Qz2f9.
Import Qz19d Qz1d Qz5 Qz3 Qz1 Qz196 Qz7e Qz4bf Qz46c Qz87f Qz87e Qz87c Qz4b.
Import Qz1b Qz3a3 Qz159 Qz359 Qz17 Qz881 Qz883 Qz62b Qz7f.
Import Qz884 Qz37d Qz30c Qz96 Qz465 Qz7a.
Import Qz88d Qz320 Qz46b Qz34f Qz31c Qz887 Qz31f.
Import Qz892 Qz894 Qz893 Qz436 Qz3fc Qz40c Qz46 Qz89e.
Import Qz88c Qz888 Qz86c Qz86f Qz89a Qz8a4 Qz62c Qz5f Qz61 Qz3c Qz3e Qz896 Qz72 Qz433.
Import Qz8a6 Qz62a Qz37e Qz86d Qz617 Qz382 Qz625 Qz626 Qz4c Qz38a Qzca.
Import Qz8ad Qz8ac Qz8ae Qz880 Qz882 Qz8a5 Qz86b Qz4be Qz6be Qzba.
Import Qz8b0 Qz8b1 Qz8b2 Qz8a9 Qz8ab Qz8b3 Qz870 Qz8b4 Qz1a3 Qz8a1 Qz886.
Import Qz8c0 Qz89d Qz63 Qz89c Qz89f Qz40a Qz891.
Import Qz8c9 Qz8ce.
Import Qz427.
Import Qz3c5 Qz49 Qz3ac Qz2a0.
Import Qzb59 Qz619.
Import Qzb55 Qzb33 Qz8d4 Qz39b Qz42a Qz624 Qzb46 Qz622 Qz3fa Qz400 Qz3f2 Qz162 Qz909.
Import Base.
Import Qzb33 Qz8d4 Qz39b Qz346 Qz29f Qz46b Qzc00 Qz3 Qz5 Qz1.
Import Qzb59 Qz162 Qz623 Qz8d5 Qzb67 Qzb5e Qzc01 Qz1034.
Import alignment.
Import Parameters SourceSemantics.
Import Qz1034 Qz1035 Qz872 Qz5e1 Qzb55 Qzb56 Qzb57 Qzb33 Qz3dd Qz328 Qz427 Qzc01.
Open Scope N_scope.
Import Qz1037 Qz1248 Qz127e Qzc14 Qz9ad Qzc5f.
Local Opaque evaluate guest_table.
Theorem floor_split_values {F}(s:state 64 F)(ws hp:word64) lo hi kinds live:
w2n sponge_frontier<=lo ->hi<=w2n ws ->aligned 3 ws ->w2n ws<=w2n hp ->w2n hp<=w2n heap_limit ->
(forall n,live n ->w2n ws<=w2n n) ->(forall n,live n ->trie_value_offset(kinds n)<>None ->sourceBase<=w2n n /\aligned 3 n /\w2n n+trie_block_bytes(kinds n)<=w2n heap_limit) ->
holds(witness_value_slices lo hi kinds live)(memory s) ->holds(disjoint_values hp kinds live)(memory s).
Proof.
intros Low Top Al Room Cap High Nodes Slices n off In Key.
pose proof(Nodes n In ltac:(rewrite Key;discriminate))as(Base & Aln & Fit).
assert(Fields:w2n n+off+16<=w2n heap_limit /\off mod 8=0).
{ destruct(kinds n);cbn[trie_value_offset trie_block_bytes]in Key,Fit;try discriminate;injection Key as <-;split;[lia|reflexivity|lia|reflexivity]. }
assert(Dom:forall o,o mod 8=0 ->w2n n+o+8<=w2n heap_limit ->ordinaryDomain(n+n2w o)%w).
{ intros o Om Ob;assert(P:w2n(n+n2w o)%w=w2n n+o)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;change(w2n heap_limit)with 2952790016 in Ob;lia).
apply heap_word_access;[rewrite P;lia|rewrite P;change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Ob;lia|].
apply aligned_iff;rewrite P;apply aligned_iff in Aln;change(w2n n mod 8=0)in Aln.
change((w2n n+o)mod 8=0);rewrite N.add_mod by discriminate;rewrite Aln,Om;reflexivity. }
split;[apply Dom;lia|split;[apply Dom;[rewrite N.add_mod by discriminate;rewrite(proj2 Fields);reflexivity|lia]|]].
pose proof(Slices n off In Key)as Span;cbn[holds witness_value_slices]in Span.
set(ptr:=theWord(memory s(n+n2w off)%w))in *;set(len:=theWord(memory s(n+n2w(off+8))%w))in *.
apply aligned_iff in Al;change(w2n ws mod 8=0)in Al.
destruct Span as[(O & ->)|(L & H)].
- split;[change heapEnd with 33806089704;cbn;lia|intro Pos;discriminate Pos].
- split;[change heapEnd with 33806089704;change(w2n heap_limit)with 2952790016 in Cap;lia|intros Pos].
pose proof(value_end_le ptr len(w2n ws)ltac:(lia)Al)as E.
assert(A:w2n(byte_align ptr)<=w2n ptr)by(rewrite byte_align_w2n;pose proof(N.mul_div_le(w2n ptr)8 ltac:(discriminate));lia).
assert(Sa:w2n sponge_frontier<=w2n(byte_align ptr)).
{ rewrite byte_align_w2n;change(w2n sponge_frontier)with 2701132496 in *.
assert(T:2701132496/8*8<=w2n ptr/8*8)by(apply N.mul_le_mono_r,N.div_le_mono;lia);exact T. }
split;[|split;[exact Sa|split;[lia|intros m Im;left;pose proof(High m Im);lia]]].
apply heap_word_access;[change sourceBase with 2701131776;change(w2n sponge_frontier)with 2701132496 in Sa;lia|
pose proof(High n In);pose proof(value_end_first ptr len Pos);change scratchStart with 2952790016;change(w2n heap_limit)with 2952790016 in Fit;lia|unfold byte_align;apply aligned_align].
Qed.
(* Publication: the forest returned by decode_witness_to_mpt (values in the witness bytes [lo,hi], nodes at or above
   the decode-time heap floor) with the decoder extras is a disjoint-value pool under the current heap pointer. *)
Theorem decoded_root_dv_pool {F}(t:state 64 F)(floor bound hp:word64) lo hi kinds live:
witness_forest t bound lo hi kinds live ->witness_range_separated 0(w2n floor)kinds live ->decoded_extras t live kinds ->
heap_ptr_at t hp ->w2n bound<=w2n hp ->w2n floor<=w2n hp ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=lo ->hi<=w2n floor ->w2n sponge_frontier+16<=w2n floor ->aligned 3 floor ->
dv_pool t hp live kinds.
Proof.
intros(Blocks & Graph & Slices) Sep (Cache & Edges) Hp Grow Room Cap Low Top Floor Al.
assert(High:forall n,live n ->w2n floor<=w2n n).
{ intros n In;destruct(Sep n In)as[Z|Z];[pose proof(trie_minimum_block(kinds n));lia|exact Z]. }
split;[exact Hp|split;[split;[intros n In;pose proof(proj1 Blocks n In);lia|exact(proj2 Blocks)]|split;[exact Graph|]]].
split;[intros n In;pose proof(High n In);lia|split;[|split;[exact Cache|exact Edges]]].
apply(floor_split_values t floor hp lo hi kinds live Low Top Al Room Cap High);[|exact Slices].
intros n In _;pose proof(High n In);pose proof(proj1 Blocks n In);split;[change sourceBase with 2701131776;change(w2n sponge_frontier)with 2701132496 in Floor;lia|split;[exact(proj1(Cache n In))|lia]].
Qed.
(* End to end at a decode_witness_to_mpt return: the dv_pool holds at the returned state for the returned root. *)
End Qz127f.
