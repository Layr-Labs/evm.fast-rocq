From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0003 ProofBatch0007 ProofBatch0004 ProofBatch0012 ProofBatch0006 ProofBatch0005 ProofBatch0009 ProofBatch0001 ProofBatch0010 ProofBatch0018 ProofBatch0011 ProofBatch0021 ProofBatch0023 ProofBatch0036 ProofBatch0020 ProofBatch0022 ProofBatch0014 ProofBatch0013 ProofBatch0035 ProofBatch0019 ProofBatch0024 ProofBatch0025 ProofBatch0026 ProofBatch0029 ProofBatch0028 ProofBatch0032 ProofBatch0031 ProofBatch0008.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.HOL.src.list.src.list Require extra.

Module Qz500.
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
Import Qz2ac Qz2a9 Qz2ab.
Definition after_bitmap:=match after_header with DecCall _ _ _ _ (Seq _ tail)=>tail|_=>panLang.Skip end.
Import Qz17.
Import Qz2e7 Qz2b2 Qz2af.
Import Qz4fc Qz4fe.
Import Qz4ff.
Theorem returned_operand_fields_kept {F} (s t:state 64 F) e msg fp sp ret :
mapped s ->empty_word s ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
scratch_below t fp sp /\ forall i,operand_offset i ->gas_cell t e i=gas_cell s e i.
Proof.
intros Map Empty De Sr Fp Sp Order Below Room E;pose proof(proj1 Map) as C.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & last & Args & L & Call & Tail & ->).
change (extra.OPT_MMAP (eval s) [panLang.Load One (source_slot 112);panLang.Load One (source_slot 120)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct (eval s (panLang.Load One (source_slot 112))) as [codeval|] in Args;try discriminate Args.
cbn [eval] in Args;unfold source_slot in Args;rewrite (increment_eval s _ _ (n2w 120) Sr) in Args;cbn [ValWord mem_load mem_load_f is_wf_shape] in Args.
destruct (classical_dec _) as [Accessible|] in Args;try discriminate Args;destruct(memory s (msg+n2w 120)%w)as[len]in Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(function_body guestFn_compute_jumpdests,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in Call end.
pose proof(returning_bitmap_length entry z len rv Map eq_refl Call)as Fit.
destruct (compute_jumpdest_footprint entry z len fp sp rv C ltac:(reflexivity) Fit Fp Sp Order Call)
as (bm & -> & Low & Size & Gl & Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set (next:=st) in Tail end.
assert (Ptrs:has_word next (strlit "e") e /\ has_word next (strlit "msg") msg /\ has_word next (strlit "jd") bm)
by (unfold next,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as [En [Mn Jd]];destruct (return_after_store _ _ _ _ _ _ Tail) as (u & Put & End).
destruct (stored_word next u _ (local_arg "jd") _ bm (increment_eval next _ _ (n2w 80) En) Jd Put) as (_ & New & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lu & Gu).
assert(Ar:scratch_below u fp e).
{ exists bm;rewrite Gu;change(globals next) with (globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity || lia. }
assert(Em:empty_word u).
{ destruct Empty as [v V];exists v;rewrite Gu;change(globals next) with (globals z);rewrite Gl,FLOOKUP_UPDATE;exact V. }
assert(Eu:has_word u (strlit "e")e) by(unfold has_word;rewrite Lu;exact En).
assert(K:word_locals [strlit "msg"] u) by(intros k [<-|[]];exists msg;unfold has_word;rewrite Lu;exact Mn).
assert(MapU:mapped u) by(exact(mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Call Map:mapped next))).
split.
{ assert(Ceiling:scratch_below u fp sp).
{ exists bm;rewrite Gu;change(globals next) with (globals z);rewrite Gl,!FLOOKUP_UPDATE;repeat split;assumption || reflexivity || lia. }
exact(bitmap_tail_retains_ceiling u last fp sp ret MapU Ceiling End). }
intros i I;assert(Small:i<280 /\ i<>80) by(unfold operand_offset in I;lia).
assert(Slot:Qz4fc.release_slot i e (e+n2w i)%w) by(repeat split;try lia).
unfold gas_cell;change(memory last (e+n2w i)%w=memory s(e+n2w i)%w).
rewrite(frame_tail_keeps_operand i I u last fp e _ ret MapU Ar Em Eu K Slot End),Other.
- change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;rewrite frame_slot_offset by lia;lia.
- intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia.
Qed.
End Qz500.

Module Qz501.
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
Import Qz2b0 Qz2e6 Qz2e8 Qz2b2.
Import Qz2e9.
Import Qz29c Qz29b Qz4fd Qz500 Qz4fc.
Lemma fresh_frame_zero_words {F} (s z:state 64 F) base pc ls sh value:
code s=guest_table ->lookup_code(code s)(strlit "memzero")[ValWord base;ValWord(n2w 280)]=Some(pc,(ls,sh)) ->
aligned 3 base ->w2n base+280<=dimword 64 ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->zero_words_before z base 35.
Proof.
intros C L A Room E;unfold lookup_code in L;rewrite C,memzero_lookup_region in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
refine(zeroed_word_range 280 _ z base value ltac:(vm_compute;reflexivity) eq_refl _ _ A Room E).
all:unfold has_word;change(locals(set_locals _ _)) with (FEMPTY |+ (strlit "dst",ValWord base) |+ (strlit "n",ValWord(n2w 280)));rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.

Theorem initialized_operand_stack {F} (s t:state 64 F) e msg sm fm ret:
mapped s ->empty_word s ->child_arena s e ->has_word s(strlit "e")e ->has_word s(strlit "msg")msg ->
has_word s(strlit "stack_mark")sm ->has_word s(strlit "mem_mark")fm ->
aligned 3 e ->w2n e+280<=dimword 64 ->
evaluate(frame_constructor_tail,s)=(Some(panSem.Return ret),t) ->
exists base,w2n base+1024<=w2n e /\child_arena t base /\gas_cell t e 8=panSem.Word base /\gas_cell t e 16=panSem.Word(n2w 0) /\gas_cell t e 232=panSem.Word(n2w 32) /\gas_cell t e 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Arena De Sr Sm Fm Align Bounds E;pose proof(proj1 Map) as C.
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & A & L & Clear & Body).
cbn [extra.OPT_MMAP eval] in A;rewrite De in A;injection A as <-.
pose proof(fresh_frame_zero_words _ _ _ _ _ _ _ C L Align Bounds Clear)as Cleared.
pose proof(Cleared 2 ltac:(lia))as Fresh;pose proof(Cleared 16 ltac:(lia))as FreshOutput.
destruct (clear_word_call s z 280 e _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl C L Align ltac:(lia) Clear) as (Gz & Clean).
pose proof (evaluate_code_invariant _ _ _ _ Clear) as Cz.
change (code z=code s) in Cz.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (args & pc2 & ls2 & sh2 & ptr & v & endstate & A2 & L2 & Alloc & Stores & ->).
change (Some[ValWord(n2w 1024)]=Some args) in A2;injection A2 as <-.
unfold lookup_code in L2;change (code (set_locals (locals s) z)) with (code z) in L2;rewrite Cz,C,scratch_lookup_sized in L2.
destruct (_ && _)%bool in L2;[injection L2 as <- <- <-|discriminate L2].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cv.
apply (scratch_sized_return (n2w 1024) _ _ _) in Alloc;[|exact (eq_trans Cz C)|reflexivity].
destruct Alloc as (hi & low & Hi & Low & Avail & Cap & -> & Mem & Gl).
set (stack:=scratch_base (n2w 1024) hi) in *.
lazymatch type of Stores with evaluate(_,?st)=_=>set (entry:=st) in Stores end.
assert (Keys:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\
has_word entry (strlit "mem_mark") fm /\ has_word entry (strlit "stack_mark") sm /\ has_word entry (strlit "stk") stack)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as (De0 & Sr0 & Fm0 & Sm0 & Stk).
destruct(return_after_store _ _ _ _ _ _ Stores) as (x & Put & T1).
destruct(store_keeps_bindings _ _ _ _ Put) as [Lx Gx].
destruct(stored_word entry x _ (local_arg "stack_mark") _ sm (increment_eval _ _ _ (n2w 208) De0) Sm0 Put) as (_ & W208 & Ox).
assert (Kx:has_word x (strlit "e") e /\ has_word x (strlit "stk") stack) by (unfold has_word;rewrite Lx;auto).
destruct Kx as [Ex Sx].
destruct(return_after_store _ _ _ _ _ _ T1) as (y & Put8 & T2).
destruct(store_keeps_bindings _ _ _ _ Put8) as (Ly & Gy).
destruct(stored_word x y _ (local_arg "stk") _ stack (increment_eval _ _ _ (n2w 8) Ex) Sx Put8) as (_ & W8 & Oy).
assert (Ey:has_word y (strlit "e") e) by (unfold has_word;rewrite Ly;exact Ex).
destruct(return_after_store _ _ _ _ _ _ T2) as (w & Put232 & Tail).
destruct(store_keeps_bindings _ _ _ _ Put232) as (Lw & Gw).
destruct(stored_word y w _ (panLang.Const(n2w 32)) _ (n2w 32) (increment_eval _ _ _ (n2w 232) Ey) eq_refl Put232) as (_ & W232 & Ow).
assert (Keys:has_word w (strlit "e") e /\ has_word w (strlit "msg") msg /\ has_word w (strlit "mem_mark") fm)
by (unfold has_word;rewrite Lw,Ly,Lx;auto).
destruct Keys as (Ew & Sw & Fw).
assert(Cell:gas_cell w e 208=panSem.Word sm).
{ unfold gas_cell;rewrite Ow,Oy;[exact W208|..];intro Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia. }
assert (Cw:code w=guest_table).
{ pose proof (evaluate_code_invariant _ _ _ _ Tail) as Last.
pose proof (evaluate_code_invariant _ _ _ _ Stores) as Earlier.
rewrite Last in Earlier;exact (eq_trans Earlier (eq_trans Cv (eq_trans Cz C))). }
assert(Mw:mapped w) by(exact(mapped_backward _ _ _ _ Tail (mapped_preserved _ _ _ _ E Map))).
destruct(header_operand_context _ _ _ _ _ _ _ Cw Ew Sw Fw Cell Bounds Tail)
as (u & last & R208 & R224 & Keep & MapU & Eu & Mu & (q & sp & Gu & Spw & Order) & Out & -> & End).
assert(Size:w2n stack+1024<=w2n e).
{ destruct Arena as (f & p & Fp & Sp & Ord & Bnd);change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord hi)) in Hi;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord low)) in Low;rewrite Gz,Sp in Hi;rewrite Gz,Fp in Low;injection Hi as <-;injection Low as <-;specialize(Cap Ord);change(w2n stack+1024<=w2n p) in Cap;lia. }
assert(Au:child_arena u e).
{ destruct Arena as (oldfp & oldsp & Gfp & Gsp & Ordered & Below).
change (FLOOKUP (globals z) (strlit "scratch_ptr")=Some(ValWord hi)) in Hi.
change (FLOOKUP (globals z) (strlit "frame_mem_ptr")=Some(ValWord low)) in Low.
rewrite Gz,Gsp in Hi;injection Hi as <-;rewrite Gz,Gfp in Low;injection Low as <-.
specialize (Cap Ordered);change (w2n stack+1024<=w2n oldsp) in Cap.
assert (Gs:globals w=globals z |+ (strlit "scratch_ptr",ValWord stack)) by (rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as <-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(EmptyU:empty_word u).
{ destruct Empty as [v0 V0];exists v0;rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry) with (globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals (set_locals _ (dec_clock _))) with (globals z);rewrite Gz;exact V0. }
destruct Au as (lowF & hiF & Fptr & Sptr & Ord & Bound).
assert(W16:gas_cell w e 16=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Ow,Oy,Ox;[change(memory v (e+n2w 16)%w=panSem.Word(n2w 0));rewrite Mem;exact Fresh|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
assert(W128:gas_cell w e 128=panSem.Word(n2w 0)).
{ unfold gas_cell;rewrite Ow,Oy,Ox;[change(memory v (e+n2w 128)%w=panSem.Word(n2w 0));rewrite Mem;exact FreshOutput|..];
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq. }
pose proof(returned_operand_fields_kept _ _ _ _ _ _ _ (MapU Mw) EmptyU Eu Mu Fptr Sptr Ord Bound Bounds End) as [FinalArena K].
assert(SpStack:FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord stack)).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry) with (globals v);rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
rewrite Sptr in SpStack;injection SpStack as ->.
exists stack;split;[exact Size|];split;[exists lowF;exact FinalArena|].
change(gas_cell last e 8=panSem.Word stack /\gas_cell last e 16=panSem.Word(n2w 0) /\gas_cell last e 232=panSem.Word(n2w 32) /\gas_cell last e 128=panSem.Word(n2w 0)).
rewrite !K,!Keep by(unfold operand_offset;auto).
repeat split;[unfold gas_cell;rewrite Ow;[exact W8|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq]|exact W16|exact W232|exact W128].
Qed.
End Qz501.

Module Qz502.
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
Import Qz501 Qz4ab.
Lemma read_constructor_mark {F}(s t:state 64 F) name key pc ls sh ret:
FLOOKUP(code s)name=Some([],(panLang.Return(Var Global key),One)) ->
lookup_code(code s)name []=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
globals t=globals s /\code t=code s /\FLOOKUP(globals s)key=Some ret.
Proof.
intros Fn Lookup Run;unfold lookup_code in Lookup;rewrite Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval set_locals globals dec_clock set_clock]in Run.
destruct(FLOOKUP(globals s)key)as[v|]eqn:Value in Run;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as <- <-;auto|discriminate Run].
Qed.
Theorem frame_new_stack_and_output {F} (s t:state 64 F) msg ret:
mapped s ->empty_word s ->has_word s(strlit "msg")msg ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists fp sp child base,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ret=ValWord child /\w2n child+280<=dimword 64 /\w2n fp<=w2n child /\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
w2n base+1024<=w2n child /\child_arena t base /\gas_cell t child 8=panSem.Word base /\gas_cell t child 16=panSem.Word(n2w 0) /\gas_cell t child 232=panSem.Word(n2w 32) /\gas_cell t child 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Msg E;pose proof(proj1 Map) as C.
assert (SM:FLOOKUP (code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One))) by (rewrite C;vm_compute;reflexivity).
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & ->).
injection Args as <-;destruct(read_constructor_mark _ _ _ _ _ _ _ _ SM Look M)as(Gu & Cu & Smark).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as (vs & pc' & ls' & sh' & m' & v & last' & Args & Look' & M' & Tail' & ->).
injection Args as <-.
lazymatch type of Look' with lookup_code (code ?st) _ _=_=>set (mid:=st) in Look' end.
assert (FM:FLOOKUP (code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One))) by (change (code mid) with (code u);rewrite Cu,C;vm_compute;reflexivity).
destruct(read_constructor_mark mid _ _ _ _ _ _ _ FM Look' M')as(Gv & Cv & Fmark).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail') as (vs & pc'' & ls'' & sh'' & ptr & z & last'' & Args & Look'' & Alloc & Rest & ->).
injection Args as <-;change (code v=code u) in Cv.
unfold lookup_code in Look'';change (code (set_var _ _ _)) with (code v) in Look'';rewrite Cv,Cu,C,scratch_lookup_sized in Look''.
destruct (_ && _)%bool in Look'';[injection Look'' as <- <- <-|discriminate Look''].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply (scratch_sized_return (n2w 280) _ _ _) in Alloc;[|exact (eq_trans Cv (eq_trans Cu C))|reflexivity].
destruct Alloc as (sp & fp & S0 & F0 & Above & Room & -> & Mz & Gz).
change (globals v=globals u) in Gv.
cbn [set_var set_locals globals dec_clock set_clock] in S0,F0;rewrite Gv,Gu in S0,F0.
change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some m')in Fmark;rewrite Gu,F0 in Fmark;rewrite S0 in Smark;injection Fmark as <-;injection Smark as <-.
set (e:=scratch_base (n2w 280) sp) in *;change(w2n fp<=w2n sp ->w2n e+280<=w2n sp)in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set (entry:=st) in Rest end.
assert (Keys:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "stack_mark") sp /\ has_word entry (strlit "mem_mark") fp)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as (De & Sr & Stack & Mark).
assert (Al:aligned 3 e=true) by (unfold e,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
assert (Ret:ret=ValWord e) by (eapply (returns_binding_sound _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
assert (A0:child_arena entry e).
{ exists fp,e;change (globals entry) with (globals z);rewrite Gz,!FLOOKUP_UPDATE;change (globals (set_locals _ (dec_clock _))) with (globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption || lia. }
assert(Ma:mapped entry) by(exact(mapped_backward _ _ _ _ Rest (mapped_preserved _ _ _ _ E Map))).
assert(Em:empty_word entry).
{ destruct Empty as [w W];exists w;change(globals entry) with (globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals(set_locals _ (dec_clock _))) with (globals v);rewrite Gv,Gu;exact W. }
assert(Cells:handler_frame_cells e).
{ apply constructor_cells.
- exact(constructor_writes_sound _ _ _ (proj1 constructor_required_stores) entry last'' e ret Ma De Rest).
- exact(constructor_writes_sound _ _ _ (proj2 constructor_required_stores) entry last'' e ret Ma De Rest). }
destruct(initialized_operand_stack entry last'' e msg sp fp ret Ma Em A0 De Sr Stack Mark Al (proj1 Cells) Rest) as (base & Limit & FinalArena & Slot & Height & Cap & Output).
pose proof(proj1 Cells)as End;exists fp,sp,e,base;repeat split;assumption || reflexivity.
Qed.
End Qz502.

Module Qz503.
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

Import Qz150 Qz2b3 Qz2b0 Qz17 Qz2a6 Qz29a Qz2a7.
Import Qza8 Qz2b4 Qz2f6.
Theorem frame_open_tail_below {F} (s t:state 64 F) child parent kind msg ceiling ret :
code s=guest_table -> child_arena s ceiling -> continuation_word s ->
has_word s (strlit "parent") parent -> has_word s (strlit "child") child ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(frame_open_tail,s)=(Some(panSem.Return ret),t) ->
(exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n ceiling /\child_arena t rec) /\
(forall a,w2n ceiling<=w2n a -> memory t a=memory s a).
Proof.
intros C (fp & sp & Fp & Sp & Order & Below) Prev P Ch K M E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 104) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & lo & Hi & Low & OrderedRec & Room & -> & Mem & Gl).
change (FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord p)) in Hi;rewrite Sp in Hi;injection Hi as <-.
change (FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord lo)) in Low;rewrite Fp in Low;injection Low as <-.
specialize (Room Order);set (rec:=scratch_base (n2w 104) sp) in *.
change (w2n rec+104<=w2n sp) in Room.
assert (Al:aligned 3 rec=true) by (unfold rec,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (R:has_word v (strlit "rec") rec) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct (call_then_return _ _ _ _ _ _ Tail) as (vs & pc & ls & sh & rv & w & Args & L & Zero & Finish).
cbn [extra.OPT_MMAP eval] in Args;rewrite R in Args;injection Args as <-.
destruct (clear_word_call v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity) eq_refl (eq_trans Cu C) L Al ltac:(pose proof (w2n_lt sp);lia) Zero) as (Gw & Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set (entry:=st) in Finish end.
destruct Prev as (prev & Prev).
assert (Now:FLOOKUP (globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change (FLOOKUP (globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change (FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct (install_continuation_footprint entry z rec parent prev child kind msg ret) as (_ & _ & Cur & _ & Other);try exact Now;try exact Finish;
try solve [unfold entry,v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption || reflexivity].
split;[exists rec;split;[exact Cur|split;[lia|]]|intros a Above].
{ assert(Ce:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Zero)(eq_trans Cu C))).
exists fp,rec;change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord rec) /\ w2n fp<=w2n rec<=w2n rec).
rewrite(full_key_kept (strlit "frame_mem_ptr") install_continuation eq_refl entry z _ Ce Finish),(full_key_kept (strlit "scratch_ptr") install_continuation eq_refl entry z _ Ce Finish).
change(globals entry) with (globals w);rewrite Gw;change(globals v) with (globals u);rewrite Gl,!FLOOKUP_UPDATE;repeat split;try reflexivity;assumption || lia. }
change (memory z a=memory s a);rewrite Other.
- change (memory w a=memory s a);rewrite Clean by (right;lia);exact (f_equal (fun m=>m a) Mem).
- intros off Off Eq;subst a;assert (off<=40) by (cbn in Off;intuition lia).
rewrite frame_slot_offset in Above by (pose proof (w2n_lt sp);lia);lia.
Qed.
End Qz503.

Module Qz504.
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
Import Qz502 Qz503.
Theorem frame_open_stack_and_output {F} (s t:state 64 F) parent kind msg ret :
mapped s ->empty_word s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists fp sp child rec base,FLOOKUP(globals s)frame_key=Some(ValWord fp) /\FLOOKUP(globals s)scratch_key=Some(ValWord sp) /\ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\child_arena t rec /\w2n rec+104<=w2n base /\w2n base+1024<=w2n child /\(w2n fp<=w2n sp ->w2n child+280<=w2n sp) /\
gas_cell t child 8=panSem.Word base /\gas_cell t child 16=panSem.Word(n2w 0) /\gas_cell t child 232=panSem.Word(n2w 32) /\gas_cell t child 128=panSem.Word(n2w 0).
Proof.
intros Map Empty Ev Cont K Msg E.
destruct (frame_open_link s t parent kind msg ret Ev Cont K Msg E) as (active & rec & prev & Ret & Global & _).
destruct (returned_decl _ _ _ _ _ _ _ E) as (pv & last & Read & Body & ->).
change (FLOOKUP (globals s) (strlit "ev")=Some pv) in Read;rewrite Ev in Read;injection Read as <-.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & val & u & z & Args & Lookup & New & Tail & ->).
assert (Arg:vs=[ValWord msg]).
{ cbn [extra.OPT_MMAP eval set_var set_locals locals] in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as <-;reflexivity. }
subst vs.
assert (Fn:FLOOKUP guest_table (strlit "frame_new")=Some([(strlit "msg",One)],(function_body guestFn_frame_new,One))) by (vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn [set_var set_locals code] in Lookup;rewrite (proj1 Map),Fn in Lookup;destruct (_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set (entry:=st) in New end.
destruct(frame_new_stack_and_output entry u msg val Map Empty eq_refl New) as (fp & sp & child & base & Fp & Sp & -> & Room & Low & Gap & Size & Arena & Base & Height & Cap & Output).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n base /\child_arena z ptr) /\ (forall a,w2n base<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_below v z child parent kind msg base ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as ((ptr & Cur & Below & NewArena) & Keep).
exists fp,sp,child,ptr,base;split;[exact Fp|split;[exact Sp|]];repeat first[exact Result|exact Global|exact Cur|exact NewArena|exact Below|exact Size|exact Gap|split].
all:lazymatch goal with |-gas_cell _ ?c ?i = ?rhs=>change(memory z(c+n2w i)%w=rhs) end;rewrite Keep;try assumption;rewrite frame_slot_offset by lia;lia.
Qed.
Theorem frame_open_operand_stack {F} (s t:state 64 F) parent kind msg fp sp len ret :
mapped s ->empty_word s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec base,ret=ValWord child /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\child_arena t rec /\w2n rec+104<=w2n base /\w2n base+1024<=w2n child /\w2n child+280<=w2n sp /\
gas_cell t child 8=panSem.Word base /\gas_cell t child 16=panSem.Word(n2w 0) /\gas_cell t child 232=panSem.Word(n2w 32).
Proof.
intros M Empty Ev Cont K Msg Fp Sp Order Sep Room Len Fit Run.
destruct(frame_open_stack_and_output s t parent kind msg ret M Empty Ev Cont K Msg Run)
as(f & p & child & rec & base & F0 & S0 & R & Current & Active & Arena & Below & Bank & End & Ptr & Height & Cap & _).
rewrite Fp in F0;injection F0 as <-;rewrite Sp in S0;injection S0 as <-;specialize(End Order).
exists child,rec,base;repeat first[assumption|split].
Qed.
End Qz504.

Module Qz505.
Import asm.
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
Import Qz2cb Qz125 Qz124 Qz7f Qzdb Qz5 Qz3 Qz1 Qz1c2 Qz1bf Qz50 Qz90 Qzc Qz3c.
Import Qz2cc Qz2ca Qz1c5 Qz251 Qz2c9.
Import Qz150 Qz2b5 Qz152.
Import Qz64 Qz2cd Qz2cf.
Import Qz2d0.
Import Qz1c6 Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz7e Qz2c1.
Import Qz2a5 ProtectedGlobal Qz1c1 Qz2d5 Qz2d8 Qz2d4.
Import Qz2d9 Qz2da Qz2db Qz2ce.
Import Qz2e3 Qz2e4 Qz17 Qz2de Qz2a6 Qz46.
Import Qz1a6.
Import Qz46d Qz4d Qze5 Qzd8 Qz2b2.
Import Qz2f1 Qz4c Qz51 Qz63.

Import Qz4ea Qz70.
Import Qz4eb.
Lemma operand_region_below ev rec tail base count:
separated_records ev rec tail ->chain_footprint tail (fun a=>w2n ev<=w2n a) ->
w2n base+32*count<=w2n ev ->
(w2n base+32*count<=w2n rec \/w2n rec+104<=w2n base) ->
operand_region ev rec tail base count.
Proof.
intros Place Old Upper Gap;pose proof(proj1(placed_basic _ _ _ Place)) as Room;destruct Place as (_ & Pos & _).
split;[lia|intros f [<-|In]].
- split.
+ intros i I;cbn [fst];right;assert(i<280) by(cbn [gas_offsets List.In] in I;intuition lia);rewrite frame_slot_offset by lia;lia.
+ intros i I;cbn [snd];assert(i<=40) by(cbn [record_offsets List.In] in I;intuition lia);unfold outside_interval;rewrite frame_slot_offset by lia;lia.
- refine(footprint_implies _ _ _ _ Old f In);intros a A;right;lia.
Qed.
End Qz505.

Module Qz506.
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
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Lemma push_lookup_width (vs:list(panSem.v 64)) b ls rt:
lookup_code guest_table (strlit "stack_push") vs=Some(b,(ls,rt)) ->
b=function_body guestFn_stack_push /\ forall v,FLOOKUP ls(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4.
Proof.
assert(D:FLOOKUP guest_table(strlit "stack_push")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_stack_push,One))) by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_ && _)%bool eqn:A;[|intros L;discriminate L].
apply Bool.andb_true_iff in A as [_ A];apply bool_decide_spec in A.
inversion A as [|x val xs vals Shape Rest];subst;inversion Rest;subst.
intros [= <- <- <-];split;[reflexivity|];intros z Z.
change(Some val=Some z) in Z;injection Z as <-.
change(Comb[One;One;One;One]=shape_of val) in Shape.
assert(Len:forall (xs:list(panSem.word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs). { induction xs;[reflexivity|cbn [List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]. }
rewrite Len;rewrite length_flatten_eq_size_of_shape,<-Shape;[reflexivity|rewrite <-Shape;reflexivity].
Qed.
Theorem stack_push_call_effect {F} (s t:state 64 F) ev rec tail base sp cap fp top es r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->
operand_region ev rec tail base (w2n cap) ->
gas_cell s ev 8=panSem.Word base ->gas_cell s ev 16=panSem.Word sp ->gas_cell s ev 232=panSem.Word cap ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n top ->w2n top<=w2n rec ->w2n sp<=w2n cap ->0<w2n cap<=1024 ->
evaluate(Call(Some(None,None))(strlit "stack_push")es,s)=(r,t) ->
match r with
|None=>current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->w2n sp=1024 /\err=ValWord(n2w 3) /\memory_globals t=memory_globals s
|_=>True end.
Proof.
intros M Ch Place Bank Base Sp Cap Hi Lo Ordered Below Height Range E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as [vs|];[|injection E as <- <-;exact I].
rewrite(proj1 M) in E;destruct(lookup_code _ _ _) as [[b [ls sh]]|] eqn:L;[|injection E as <- <-;exact I].
destruct(push_lookup_width _ _ _ _ L) as [-> Width].
destruct(clock s=?0);[injection E as <- <-;exact I|];rewrite fix_clock_evaluate in E.
set(x:=set_locals ls(dec_clock s)) in E.
destruct(same_memory_chain s x ev rec tail eq_refl Ch) as (Cx & Wx).
destruct(evaluate(_,x)) as [[res|] u] eqn:R;[destruct res|];try solve[injection E as <- <-;exact I].
- destruct(negb _) in E;[injection E as <- <-;exact I|injection E as <- <-].
destruct(returning_stack_push x u ev rec tail base sp cap fp top _ M Cx Place Bank Base Sp Cap Hi Lo Ordered Below Height Range Width R) as [Cu Le].
destruct(same_memory_chain u (set_locals(locals s)u) _ _ _ eq_refl Cu) as [Ct Eq];split;[exact Ct|lia].
- injection E as <- <-;intros ->;exact(caught_stack_push x u ev sp cap _ M (proj1 Place) (proj1 Ch) Sp Cap Height (proj2 Range) R).
Qed.
End Qz506.

Module Qz507.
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
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz504 Qz505 Qz506 Qz2b0.
Import Parameters.
Definition operand_layout {F} (s:state 64 F) ev rec tail:=
exists base sp cap,operand_region ev rec tail base (w2n cap) /\gas_cell s ev 8=panSem.Word base /\gas_cell s ev 16=panSem.Word sp /\gas_cell s ev 232=panSem.Word cap /\w2n sp<=w2n cap /\0<w2n cap<=1024 /\child_arena s rec.


Corollary placed_push_effect {F} (s t:state 64 F) ev rec tail es r:
mapped s ->current_chain s ev rec tail ->separated_records ev rec tail ->operand_layout s ev rec tail ->
evaluate(Call(Some(None,None))(strlit "stack_push")es,s)=(r,t) ->
match r with
|None=>current_chain t ev rec tail /\chain_weight t ((ev,rec)::tail)<=chain_weight s ((ev,rec)::tail)
|Some(Exception tag err)=>tag=strlit "EvmErr" ->memory_globals t=memory_globals s
|_=>True end.
Proof.
intros M C P (base & sp & cap & Bank & Base & Sp & Cap & Height & Range & fp & top & Lo & Hi & Ord & Below) Run.
pose proof(stack_push_call_effect s t ev rec tail base sp cap fp top es r M C P Bank Base Sp Cap Hi Lo Ord Below Height Range Run) as Bound.
destruct r as [[]|];try exact I;try exact Bound;intros T;exact(proj2(proj2(Bound T))).
Qed.
End Qz507.

Module Qz508.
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
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz507 Qz2b0 Qz1a6.
Lemma operand_layout_transport {F} (s t:state 64 F) ev rec tail:
globals t=globals s ->(forall i,List.In i [8;16;232] ->gas_cell t ev i=gas_cell s ev i) ->
operand_layout s ev rec tail ->operand_layout t ev rec tail.
Proof.
intros G Cells (base & sp & cap & Region & B & S & C & Height & Range & Arena).
exists base,sp,cap;rewrite !Cells by(cbn;auto);split;[exact Region|];unfold child_arena in *;rewrite G;auto 8.
Qed.
Lemma same_memory_operands {F} (s t:state 64 F) ev rec tail:
memory_globals t=memory_globals s ->operand_layout s ev rec tail ->operand_layout t ev rec tail.
Proof.
intros Eq;injection Eq as Mem Gl;apply operand_layout_transport;[exact Gl|intros;unfold gas_cell;rewrite Mem;reflexivity].
Qed.
Theorem charge_preserves_operands {F} (s t:state 64 F) ev rec tail v:
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->operand_layout s ev rec tail ->
evaluate(function_body guestFn_charge_gas,s)=(Some(panSem.Return v),t) ->operand_layout t ev rec tail.
Proof.
intros Ev Layout R;destruct(charge_gas_frame s t ev v Ev R) as (G & W).
apply(operand_layout_transport s t ev rec tail G);[|exact Layout].
intros i [<-|[<-|[<-|[]]]];unfold gas_cell;apply W;intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
Qed.
End Qz508.

Module Qz509.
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
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz2b0 Qz1a6.
Import Qz508 Qz507.
Definition immediate_suffix:prog 64:=match function_body guestFn_op_push with Seq _ q=>q|_=>panLang.Skip end.
Definition immediate_price (n:word 64):word 64:=if bool_decide(n=n2w 0) then n2w 2 else n2w 3.
Theorem immediate_charge_selected {F} (s:state 64 F) n:
has_word s(strlit "nbytes")n ->
evaluate(function_body guestFn_op_push,s)=evaluate(charge_first(strlit "charge_gas")(immediate_price n)immediate_suffix,s).
Proof.
intros N;unfold charge_first;rewrite(evaluate_eqn(function_body guestFn_op_push)),(evaluate_eqn(Seq _ _));cbn [function_body guestFn_op_push body evaluate_body immediate_suffix].
rewrite(evaluate_eqn(If _ _ _));cbn [evaluate_body eval];rewrite N;cbn [ValWord word_cmp];unfold immediate_price.
destruct(bool_decide(n=n2w 0));reflexivity.
Qed.
End Qz509.

Module Qz50a.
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
Import Qz14f.
Import Qz4d3 Qza8 Qz17e Qz93 Qz15f.
Import Qz50.
Import Qz159 Qz4d4 Qz3e Qz51 Qz4c.
Definition buffer_prefix:prog 64:=match function_body guestFn_buffer_read with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Definition clip_avail:prog 64:=If(Cmp Lower(Var Local(strlit "size"))(Var Local(strlit "avail")))
(Assign Local(strlit "avail")(Var Local(strlit "size"))) panLang.Skip.
Lemma clip_avail_result {F} (s t:state 64 F) size avail:
has_word s(strlit "size")size ->has_word s(strlit "avail")avail ->evaluate(clip_avail,s)=(None,t) ->
exists n,w2n n<=w2n size /\has_word t(strlit "avail")n /\memory_globals t=memory_globals s /\
(forall k,k<>strlit "avail" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k).
Proof.
intros S A E;rewrite evaluate_eqn in E;cbn [clip_avail evaluate_body eval] in E;rewrite S,A in E;cbn [ValWord word_cmp] in E;rewrite word_lo_w2n in E.
destruct(N.ltb_spec(w2n size)(w2n avail)).
- change(negb(bool_decide(n2w 1=n2w 0:>word 64))) with true in E;cbn iota in E;rewrite(evaluate_eqn(Assign _ _ _)) in E;cbn [evaluate_body eval] in E;rewrite S in E;destruct(is_valid_value _ _ _ _) in E;[injection E as <-|discriminate E].
exists size;split;[lia|split;[apply bind_same|split;[reflexivity|]]];intros k Ne;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- change(negb(bool_decide(n2w 0=n2w 0:>word 64))) with false in E;cbn iota in E;rewrite(evaluate_eqn panLang.Skip) in E;injection E as <-;exists avail;repeat split;auto;lia.
Qed.
Theorem buffer_prefix_range {F} (s t:state 64 F) base size len start:
code s=guest_table ->has_word s(strlit "out")base ->has_word s(strlit "size")size ->has_word s(strlit "avail")(n2w 0) ->
has_word s(strlit "buf_len")len ->has_word s(strlit "start")start ->
w2n size+32<dimword 64 ->w2n base+w2n size<=dimword 64 ->evaluate(buffer_prefix,s)=(None,t) ->
exists n,w2n n<=w2n size /\has_word t(strlit "avail")n /\has_word t(strlit "out")base /\has_word t(strlit "size")size /\globals t=globals s /\unchanged_around_bytes s t (w2n base)(w2n size).
Proof.
intros C Out S A Len Start Fit Room E.
destruct(if_or_skip _ _ _ _ E) as [(w & _ & _ & R)| ->].
2:{exists(n2w 0);repeat first[exact A|exact Out|exact S|reflexivity|split|intros a H;reflexivity|apply N.le_0_l]. }
destruct(seq_done _ _ _ _ R) as (x & Assign & Rest);destruct(seq_done _ _ _ _ Rest) as (y & Clip & Copy).
destruct(assignment_state _ _ _ _ Assign) as (v & Sub & ->).
cbn [eval extra.OPT_MMAP] in Sub;rewrite Len,Start in Sub;injection Sub as <-.
lazymatch type of Clip with evaluate(_,?st)=_=>set(u:=st) in * end.
assert(Su:has_word u(strlit "size")size) by(unfold u,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
destruct(clip_avail_result u y size _ Su ltac:(apply bind_same) Clip) as (n & Bound & Av & Same & Keys).
assert(Oy:has_word y(strlit "out")base) by(unfold has_word;rewrite Keys by discriminate;unfold u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sy:has_word y(strlit "size")size) by(unfold has_word;rewrite Keys by discriminate;exact Su).
injection Same as Mem G;assert(Cy:code y=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Clip) C)).
lazymatch type of Copy with evaluate(Call _ _ [_;?src;_],y)=_=>destruct(copy_call_range y t (Var Local(strlit "out")) src (Var Local(strlit "avail")) base (w2n n) Cy Oy ltac:(rewrite n2w_w2n;exact Av) ltac:(lia) ltac:(lia) Copy) as (L & W) end.
lazymatch type of Copy with evaluate(?p,_)=_=>pose proof(globals_check_sound _ copy_globals_env p eq_refl y t _ Cy Copy) as Gt end.
exists n;split;[exact Bound|];unfold has_word;rewrite L;repeat split;try assumption.
- exact(eq_trans Gt G).
- intros a H;rewrite W by lia;exact(f_equal(fun m=>m a) Mem).
Qed.
End Qz50a.

Module Qz50b.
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
Import Qz14f.
Import Qz4d3 Qza8 Qz17e Qz93 Qz15f.
Import Qz50.
Import Qz159 Qz4d4 Qz3e Qz51 Qz4c.
Import Qz50a Qz131.
Definition buffer_end:prog 64:=match function_body guestFn_buffer_read with Dec _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Theorem buffer_read_range {F} (s t:state 64 F) base size len start ret:
code s=guest_table ->has_word s(strlit "out")base ->has_word s(strlit "size")size ->
has_word s(strlit "buf_len")len ->has_word s(strlit "start")start ->
w2n size+32<dimword 64 ->w2n base+w2n size<dimword 64 ->
evaluate(function_body guestFn_buffer_read,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\unchanged_around_bytes s t (w2n base)(w2n size).
Proof.
intros C Out S Len Start Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E) as (z & last & [= <-] & Run & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st) in Run end.
assert(Keys:forall k w,k<>strlit "avail" ->has_word s k w ->has_word entry k w).
{ intros k w Ne H;unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact H. }
destruct(seq_return_after buffer_prefix buffer_end entry last ret (fun a b v R=>falls_through_sound buffer_prefix eq_refl a b _ R) Run) as (u & Pref & End).
destruct(buffer_prefix_range entry u base size len start C (Keys (strlit "out") _ ltac:(discriminate) Out) (Keys (strlit "size") _ ltac:(discriminate) S) ltac:(apply bind_same)
(Keys (strlit "buf_len") _ ltac:(discriminate) Len)(Keys (strlit "start") _ ltac:(discriminate) Start) Fit ltac:(lia) Pref) as (n & Small & Av & Ou & Su & Gu & Prefix).
destruct(call_then_return _ _ _ _ _ _ End) as (vs & b & ls & sh & rv & mid & A & L & Clear & Return).
rewrite(return_zero_state _ _ _ Return).
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Pref) C)).
cbn [extra.OPT_MMAP eval] in A;rewrite Ou,Av,Su in A;injection A as <-.
unfold lookup_code in L;rewrite Cu,memzero_lookup_region in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(dst:=(base+(n+n2w 0))%w).
assert(At:w2n dst=w2n base+w2n n).
{ unfold dst;rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n n) at 1;apply frame_slot_offset;lia. }
assert(Bytes:(size-n)%w=n2w(w2n size-w2n n)) by(rewrite <-(n2w_w2n(size-n)%w);rewrite word_sub_w2n by(apply WORD_LS;exact Small);reflexivity).
lazymatch type of Clear with evaluate(_,?st)=_=>set(inner:=st) in Clear end.
assert(N:has_word inner(strlit "n")(n2w(w2n size-w2n n))) by(rewrite <-Bytes;reflexivity).
pose proof(cleared_range inner mid dst (w2n size-w2n n) rv eq_refl N ltac:(lia) ltac:(lia) Clear) as Z.
split;[exact(eq_trans(memzero_keeps_globals inner mid _ Cu Clear) Gu)|].
intros a Outside;change(memory mid a=memory s a);rewrite Z by lia;exact(Prefix a Outside).
Qed.
End Qz50b.

Module Qz50c.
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
Import Qz14f.
Import Qz4d3 Qza8 Qz17e Qz93 Qz15f.
Import Qz50.
Import Qz159 Qz4d4 Qz3e Qz51 Qz4c.
Import Qz50a Qz131.
Import Qz50b.
Lemma five_scalar_args (a b c d e:mlstring) (vs:list(panSem.v 64)):
list.LIST_REL (fun p v=>snd p=shape_of v) [(a,One);(b,One);(c,One);(d,One);(e,One)] vs ->
exists wa wb wc wd we,vs=[ValWord wa;ValWord wb;ValWord wc;ValWord wd;ValWord we].
Proof.
intro H;repeat match goal with
|R:list.LIST_REL _ (_::_) _ |- _=>inversion R;subst;clear R
|R:list.LIST_REL _ [] _ |- _=>inversion R;subst;clear R end.
repeat match goal with H:snd (_,One)=shape_of ?v |- _=>change(One=shape_of v) in H;destruct v as [[?]| | ];try discriminate H end;repeat eexists.
Qed.
Lemma buffer_call_range {F} (s t:state 64 F) buf len start size out n dst:
code s=guest_table ->eval s size=Some(ValWord n) ->eval s out=Some(ValWord dst) ->
w2n n+32<dimword 64 ->w2n dst+w2n n<dimword 64 ->
evaluate(Call(Some(None,None))(strlit "buffer_read")[buf;len;start;size;out],s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst)(w2n n).
Proof.
intros C Sz Out Fit Room E;rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP] in E;rewrite Sz,Out in E.
destruct(eval s buf) as [v0|],(eval s len) as [v1|],(eval s start) as [v2|];cbn [option.OPTION_BIND Basics.compose] in E;try discriminate E.
assert(Fn:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One))) by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct(_ && _)%bool eqn:A in E;[|discriminate E];apply Bool.andb_true_iff in A as [_ Shape];apply bool_decide_spec in Shape.
destruct(five_scalar_args _ _ _ _ _ _ Shape) as (a & b & c & d & e & Eq);injection Eq as -> -> -> <- <-.
destruct(clock s=?0) in E;[discriminate E|];rewrite fix_clock_evaluate in E;lazymatch type of E with context[evaluate(_,?st)]=>set(entry:=st) in E end.
destruct(evaluate(_,entry)) as [[r|] u] eqn:Call;[destruct r|];try discriminate E;destruct(negb _) in E;[discriminate E|injection E as <-].
split;[reflexivity|exact(buffer_read_range entry u dst n b c v C eq_refl eq_refl eq_refl eq_refl Fit Room Call)].
Qed.
End Qz50c.

Module Qz50d.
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
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qza4 Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz1a6.
Import Qz508 Qz507.
Import Qz509 Qz1ad Qz4b Qz2b0.
Definition immediate_buffer:prog 64:=match immediate_suffix with DecCall _ _ _ _ (DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Lemma immediate_buffer_allocated {F} (s t:state 64 F) hp n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->has_word s(strlit "nbytes")n ->
evaluate(immediate_suffix,s)=(Some(panSem.Return ret),t) ->
exists (x last:state 64 F),mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))) /\
has_word x(strlit "mark")hp /\has_word x(strlit "tmp")hp /\has_word x(strlit "nbytes")n /\
w2n hp+32<=w2n heap_limit /\evaluate(immediate_buffer,x)=(Some(panSem.Return ret),last) /\memory_globals t=memory_globals last.
Proof.
intros M Hp Hcap N E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & v & u & z & A & L & Mark & Rest & ->);injection A as <-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One))) by(rewrite(proj1 M);exact heap_mark_entry).
pose proof(mark_keeps_memory s u _ _ _ _ _ _ Fn L Mark) as Mu.
destruct(mark_binding_return _ _ _ _ _ s u _ _ Fn Hp L Mark) as (Gu & Cu & ->).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Rest) as (vs & b & ls' & sh' & v & mid & last & Args & Look & Alloc & Tail & ->);injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _)) with (code u) in Look;rewrite Cu,(proj1 M),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st) in Alloc end.
destruct(heap_alloc_return entry mid (n2w 32) v (eq_trans Cu(proj1 M)) eq_refl Alloc) as (p & Ptr & Fits & Top & -> & Mm & Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p)) in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
assert(Map:mapped mid) by(exact(mapped_preserved _ _ _ _ Alloc (mapped_preserved _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s |+ (strlit "heap_ptr",ValWord(heap_next hp(n2w 32))));rewrite Gm;change(globals entry) with (globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _ (Fits Hcap) Top)].
Qed.
End Qz50d.

Module Qz50e.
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
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz15f Qz17e Qz93 Qz4ea Qz1b Qz4c Qz4e1.
Import Qz4ee Qz4a Qz3c.
Import Qz4ef Qz4f0.
Import Qz4f1 Qz131.
Import Qz4f5 Qz4f8 Qz4fb.
Import Qz1a6.
Import Qz508 Qz507.
Import Qz509 Qz1ad Qz4b Qz2b0.
Import Qz50c Qz50d Qz464 Qza4.
Definition immediate_push_end:prog 64:=match immediate_buffer with Seq _ (DecCall _ _ _ _ (Seq _ q))=>q|_=>panLang.Skip end.
Lemma release_mark_effect {F} (s t:state 64 F) mark:
code s=guest_table ->has_word s(strlit "mark")mark ->
evaluate(Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")],s)=(None,t) ->
locals t=locals s /\memory t=memory s /\globals t=globals s |+ (strlit "heap_ptr",ValWord mark).
Proof.
intros C Mk Run;rewrite evaluate_eqn in Run;cbn [evaluate_body extra.OPT_MMAP eval] in Run;rewrite Mk in Run;cbn [option.OPTION_BIND] in Run.
unfold lookup_code in Run;rewrite C,heap_release_entry in Run;destruct(_ && _)%bool in Run;[|discriminate Run].
destruct(clock s=?0) in Run;[discriminate Run|];rewrite fix_clock_evaluate,(evaluate_eqn(function_body guestFn_heap_release)) in Run.
cbn [function_body guestFn_heap_release body evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;cbn [evaluate_body eval] in Run.
lazymatch type of Run with context[FLOOKUP ?ls (strlit "m")]=>change(FLOOKUP ls(strlit "m")) with (Some(ValWord mark)) in Run end.
cbn iota in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run];rewrite(evaluate_eqn(panLang.Return _)) in Run;cbn [evaluate_body eval] in Run.
destruct(_<=?_) in Run;[|discriminate Run];destruct(negb _) in Run;[discriminate Run|injection Run as <-;auto].
Qed.
Lemma immediate_buffer_return {F} (s t:state 64 F) dst n mark ret:
mapped s ->has_word s(strlit "tmp")dst ->has_word s(strlit "nbytes")n ->has_word s(strlit "mark")mark ->w2n n<=32 ->
w2n dst+32<dimword 64 ->evaluate(immediate_buffer,s)=(Some(panSem.Return ret),t) ->
exists (x z:state 64 F),mapped x /\globals x=globals s |+ (strlit "heap_ptr",ValWord mark) /\unchanged_around_bytes s x (w2n dst)(w2n n) /\
evaluate(immediate_push_end,x)=(Some(panSem.Return ret),z) /\memory_globals t=memory_globals z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in immediate_buffer with Seq ?p ?q=>destruct(seq_return_after p q s t ret (fun a b w R=>frame_statement_exit p eq_refl a b w R) Run) as (u & Read & Body) end.
lazymatch type of Read with evaluate(Call _ _ [?a;?b;?c;?d;?e],_)=_=>destruct(buffer_call_range s u a b c d e n dst (proj1 M) N D ltac:(change(dimword 64) with 18446744073709551616;lia) ltac:(lia) Read) as (Lu & Gu & W) end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body) as (vs & pc & ls & sh & v & y & z & _ & Look & Decode & Rest & ->).
assert(Cu:code u=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5 (strlit "u256_from_be")=true) by(vm_compute;reflexivity).
pose proof(arithmetic_reader_sound 5 _ Ok _ _ _ _ Look (set_locals ls(dec_clock u)) y _ Cu Decode) as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st) in Rest;destruct(seq_return_after p q entry z ret (fun a b w R=>frame_statement_exit p eq_refl a b w R) Rest) as (x & Release & Tail) end.
assert(Ce:code entry=guest_table) by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode) Cu)).
assert(Me:has_word entry(strlit "mark")mark) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(release_mark_effect entry x mark Ce Me Release) as (_ & Mx & Gx).
exists x,z;split;[exact(mapped_preserved _ _ _ _ Release (mapped_preserved _ _ _ _ Decode (mapped_preserved _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry) with (globals y);change(globals y=globals u) in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
End Qz50e.

Module Qz50f.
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
Import Qz4dc Qz1c8.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Definition leaf_release_tail:=Seq(Call(Some(None,None))(strlit "heap_release")[loc "mark"])(panLang.Return(loc "r")).
Definition leads_to_release(p:prog 64):=match p with Seq(Call _ f _) (panLang.Return _)=>bool_decide(f=strlit "heap_release")|_=>false end.
Definition leaf_heap_body:=function_body guestFn_ws_account_leaf.
Definition leaf_mark_tail:=match leaf_heap_body with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Example leaf_heap_mark_path:prefix_target leads_to_release [strlit "mark"] leaf_mark_tail=Some leaf_release_tail.
Proof. reflexivity. Qed.
Local Opaque guest_table guestAst evaluate leaf_mark_tail.
Definition heap_scope (tail:prog 64):=DecCall(strlit "mark") One(strlit "heap_mark")[]tail.
Definition heap_scope_exit (e:exp 64):=Seq(Call(Some(None,None))(strlit "heap_release")[loc "mark"])(panLang.Return e).
Lemma returned_empty_locals {F}(x v:state 64 F)e ret:evaluate(panLang.Return e,x)=(Some(panSem.Return ret),v) ->v=empty_locals x.
Proof. rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval x e);[destruct(_<=?_)|];intro E;try discriminate E;injection E as _ <-;reflexivity. Qed.
Lemma scoped_heap_restored {F} tail result_expr(s t:state 64 F) hp ret:
prefix_target leads_to_release [strlit "mark"] tail=Some(heap_scope_exit result_expr) ->
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->evaluate(heap_scope tail,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros Capture C Hp E;unfold heap_scope in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as(vs & p & ls & rt & mark & z & last & _ & L & B & Run & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L) as ->.
destruct(encoding_return (set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr")) hp mark Hp B) as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(M:has_word en(strlit "mark")hp) by(unfold en,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(checked_prefix_path _ _ _ _ Capture _ _ _ _ _ (reached_root _ en) Run) as(u & v & Path & Site & Slots & End).
assert(Mu:has_word u(strlit "mark")hp) by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact M).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ End) as(last' & R & Data);rewrite Run in R;injection R as <-.
destruct(returning_sequence (Call(Some(None,None))(strlit "heap_release")[loc "mark"]) (panLang.Return result_expr) u v ret eq_refl End) as(x & Release & Exit).
destruct(release_mark_effect u x hp (path_code tail en C _ _ Site) Mu Release) as(_ & _ & G).
apply returned_empty_locals in Exit;subst v;pose proof(f_equal snd Data) as Gl;change(globals last=globals x) in Gl.
change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl,G,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma account_leaf_restores_heap {F}(s t:state 64 F) hp ret:code s=guest_table ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->evaluate(leaf_heap_body,s)=(Some(panSem.Return ret),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof. exact(scoped_heap_restored leaf_mark_tail (loc "r") s t hp ret leaf_heap_mark_path). Qed.
Definition address_heap_tail:=match function_body guestFn_compute_contract_address with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma address_heap_mark_path:prefix_target leads_to_release [strlit "mark"] address_heap_tail=Some(heap_scope_exit(Const(n2w 0))).
Proof. reflexivity. Qed.
End Qz50f.

Module Qz510.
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
Import Qz4dc Qz1c8.
Import Qz50e Qz1ad Qz3ac Qz199 Qz321 Qz2a0 Qz356 Qz40a Qz2a5 Qz357 Qz72.
Import Qz49 Qz50f Qz390 Qz1b1 Qz71 Qz97 Qza1.
Definition floor_base f:=if decide(f=strlit "alloc") then true else if decide(f=strlit "ws_account_leaf") then true else enabled(checked_keys(strlit "heap_ptr"))f.
Lemma floor_base_sound {F} low:@credit_env(allocated_through low) F floor_base.
Proof.
intros f;unfold floor_base;destruct(decide _) as[->|_];[intro H;exact(allocator_heap_floor low (strlit "alloc") eq_refl)|].
destruct(decide _) as[->|_].
- intros _ vs p ls sh L s t val Map (hp & Hp & Range) E.
assert(Fn:FLOOKUP guest_table(strlit "ws_account_leaf")=Some([(strlit "addr",One)],(leaf_heap_body,Comb[One;One;One]))) by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map) Fn ltac:(rewrite(proj1 Map);exact L)) as ->.
exists hp;split;[exact(account_leaf_restores_heap (set_locals ls s) t hp val (proj1 Map) Hp E)|exact Range].
- intros Ok vs p ls sh L s t val Map (hp & Hp & Range) E;exists hp;split;[|exact Range].
rewrite(checked_keys_sound (strlit "heap_ptr") f Ok _ _ _ _ L (set_locals ls s) t _ (proj1 Map) E);exact Hp.
Qed.
Definition floor_read_names:=List.map strlit ["htab_new";"htab_find_leaf";"htab_first_diff";"memcpy";"htab_grow";"htab_new_node";"htab_new_internal";"htab_new_leaf";"memeq";"htab_set";"acct_new";"acct_empty";"htab_get";"record_pre_state_read";"memzero";"mpt_fail";"rlp_fail";"rlp_read_length";"rlp_item_header";"_rlp_validate_items_body";"scratch_mark";"rlp_validate_items";"rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_item_total_unchecked";"rlp_list_to_slices"].
Definition floor_reads:=fold_left add_arena_routine floor_read_names floor_base.
Lemma floor_reads_sound {F} low:@credit_env(allocated_through low) F floor_reads.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) floor_read_names floor_base (floor_base_sound low)). Qed.
Example floor_decode_calls:floor_reads(strlit "rlp_decode_fully")=true /\arena_check floor_reads account_tail=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma floor_decode_account {F} low:@credit_call_effect(allocated_through low) F (strlit "decode_account_from_leaf").
Proof.
intros vs p ls sh L s t v M A E.
assert(D:FLOOKUP guest_table(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(function_body guestFn_decode_account_from_leaf,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
destruct(returned_decl _ _ _ _ _ _ _ E) as(it & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R) as(err & z & _ & T & ->).
lazymatch type of T with evaluate(_,?entry)=_ =>
destruct(after_caught_rlp_code 20 (strlit "it") (strlit "rlp_decode_fully") _ account_tail entry z v (proj1 M) T)
as(args & pc & lc & rt & item & out & _ & found & call & tail);
pose proof(floor_reads_sound low (strlit "rlp_decode_fully") (proj1 floor_decode_calls) _ _ _ _ found (dec_clock entry) out item M A call) as Kept end.
lazymatch type of tail with evaluate(_,?entry)=_=>exact(credit_check_sound _ (unrelated_heap_floor low) _ (floor_reads_sound low) account_tail (proj2 floor_decode_calls) entry z _ (mapped_preserved _ _ _ _ call M) Kept tail Logic.I) end.
Qed.
Definition with_floor_decoder f:=if decide(f=strlit "decode_account_from_leaf")then true else floor_reads f.
Lemma with_floor_decoder_sound {F} low:@credit_env(allocated_through low) F with_floor_decoder.
Proof. intros f;unfold with_floor_decoder;destruct(decide _) as[->|_];[intros _;apply floor_decode_account|apply floor_reads_sound]. Qed.
Definition tx_heap_names:=List.map strlit ["heap_mark";"keccak_f1600";"keccak_absorb_block";"keccak256";"key_to_nibbles";"trie_walk";"trie_lookup";"ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"rlp_be_len";"rlp_put_be";"rlp_write_header";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"compute_contract_address"].
Definition other_tx_heap_env:=fold_left add_arena_routine tx_heap_names with_floor_decoder.
Lemma other_tx_heap_env_sound {F} low:@credit_env(allocated_through low) F other_tx_heap_env.
Proof. exact(fold_property add_arena_routine (@credit_env(allocated_through low) F)
(@extend_credit_env(allocated_through low)(unrelated_heap_floor low)F) tx_heap_names with_floor_decoder (with_floor_decoder_sound low)). Qed.

Definition tx_heap_env f:=if decide(f=strlit "compute_contract_address")then true else other_tx_heap_env f.
Lemma tx_heap_env_sound {F} low:@credit_env(allocated_through low) F tx_heap_env.
Proof.
intros f;unfold tx_heap_env;destruct(decide _) as[->|_];[|apply other_tx_heap_env_sound].
intros _ vs p ls sh L s t val Map(hp & Hp & Range) E.
assert(Fn:FLOOKUP guest_table(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],(heap_scope address_heap_tail,One))) by(vm_compute;reflexivity).
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Map) Fn ltac:(rewrite(proj1 Map);exact L)) as ->.
exists hp;split;[exact(scoped_heap_restored _ _ (set_locals ls s) t hp val address_heap_mark_path (proj1 Map) Hp E)|exact Range].
Qed.
End Qz510.

Module Qz511.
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
Import Qz4bf Qz2c8.
Fixpoint spine_check ds (origin stop:prog 64->bool)(p:prog 64):bool:=match ds,p with
|[],_=>stop p
|seq_second::rest,Seq a b=>negb(stop p)&&negb(path_mark rest origin a)&&spine_check rest origin stop b
|declaration_tail::rest,Dec _ _ _ b|binding_tail::rest,DecCall _ _ _ _ b=>negb(stop p)&&spine_check rest origin stop b
|_,_=>false end.
Local Opaque guest_table guestAst evaluate.
Theorem lexical_prefix {F} ds origin stop p goal(s t:state 64 F):unique_route ds origin p goal ->
spine_check ds origin stop p=true ->code s=guest_table ->follows_route ds p s goal t ->caller_path stop goal t p s.
Proof.
revert p s;induction ds as[|d rest IH];intros p s U Check C Path.
- destruct Path as[<- <-];apply at_mark;exact Check.
- destruct Path as(b & u & D & Edge & Tail).
assert(Next:unique_route rest origin b goal) by(cbn [unique_route] in U;rewrite D in U;exact(proj2 U)).
assert(Cu:code u=guest_table) by exact(child_code _ _ _ _ C Edge).
destruct d,p;try discriminate Check;injection D as <-;cbn [spine_check] in Check;repeat rewrite andb_true_iff in Check.
+ destruct Check as((Off & Other) & Ok);apply negb_true_iff in Off,Other.
inversion Edge;subst;[pose proof(unique_mark _ _ _ _ Next);congruence|].
eapply after_seq;[exact Off|eassumption|eapply IH;eassumption].
+ destruct Check as(Off & Ok);apply negb_true_iff in Off;inversion Edge;subst.
eapply after_dec;[exact Off|eassumption|reflexivity|eapply IH;eassumption].
+ destruct Check as(Off & Ok);apply negb_true_iff in Off;destruct U as(((Decl & _) & _) & _);inversion Edge;subst.
* match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(marked_call_origin (path_mark rest origin) no_origin Decl _ _ _ _ _ _ C E (unique_mark _ _ _ _ Next)) as Bad;discriminate Bad end.
* eapply after_bind;first [exact Off|eassumption|reflexivity|eapply IH;eassumption].
Qed.
End Qz511.

Module Qz512.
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
Definition tx_fields:=match transaction_constructor with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition tx_fields_steps:=spine_route transaction_route_mark tx_fields.
Definition tx_before_message:=before_mark process_message_binding tx_fields.
Definition tx_setup_arenas:=add_marked_routine (fold_left add_arena_routine (floor_read_names++tx_heap_names) runtime_effects) (strlit "compute_contract_address").
Lemma tx_setup_arenas_sound {F}:@arena_env F tx_setup_arenas.
Proof. apply extend_marked_env;exact(fold_arena_env _ _ (@runtime_effects_sound F)). Qed.
Example priced_heap_prefix:
arena_check tx_setup_arenas tx_before_message=true /\arena_check tx_heap_env tx_before_message=true /\
spine_check tx_fields_steps transaction_route_mark process_message_binding tx_fields=true /\slot_route(strlit "m")tx_fields_steps tx_fields=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma tx_fields_unique:unique_route tx_fields_steps transaction_route_mark tx_fields invoke_message.
Proof. exact(proj2 transaction_constructor_route). Qed.
End Qz512.

Module Qz513.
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
Import Qz4d5 Qza8 Qz199 Qzd7.
Import Qz4d Qz4d6 Qz4da Qz4c Qz70 Qz4d9 Qz399 Qz3a8 Qz3a7.
Import Qz4db.
Import Qz4dc Qz1c8 Qz512.






Lemma allocated_operand_frame {F}(s t:state 64 F) msg:memory_globals t=memory_globals s ->allocated_operand s msg ->allocated_operand t msg.
Proof.
intros E(hp & fp & sp & Ptr & Ord & End & Gas);unfold memory_globals in E;injection E as M G.
exists hp,fp,sp;split;[unfold arena_pointers;rewrite G;exact Ptr|split;[exact Ord|split;[exact End|unfold cell_nat,gas_cell in *;rewrite M;exact Gas]]].
Qed.
Local Opaque guest_table route_body process_body system_route invoke_message create_route.
End Qz513.

Module Qz514.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz4ce Qz321 Qz1a3 Qz191 Qz17 Qz2a3 Qz7e Qzca.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz4cf Qz2b2 Qz131.
Definition collision_guard:=match create_branch with DecCall _ _ _ _ (Seq(If g _ _) _)=>g|_=>Const(n2w 0) end.
Definition creation_call:prog 64:=Call(Some(Some(Local,strlit "frame"),None))(strlit "process_create_message")[Var Local(strlit "msg")].
Definition deploy_arguments:=[panLang.Load One(increment(strlit "msg")(n2w 32))].
Example creation_shape:create_branch=DecCall(strlit "dep")One(strlit "account_deployable") deploy_arguments
(Seq(If collision_guard collision_stores Skip)creation_call).
Proof. reflexivity. Qed.
Local Opaque collision_guard creation_call collision_stores.
End Qz514.

Module Qz515.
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
Definition create_setup_names:=List.map strlit ["ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"htab_item";"trap_with";"alloc";"htab_del";"jdel";"sk_make";"destroy_storage";"mark_account_created";"acct_copy";"u256_is_zero";"acct_is_empty";"jset";"set_account";"destroy_account";"modify_state_commit";"increment_nonce";"state_snapshot"].
Definition create_arena_env:=fold_left add_arena_routine create_setup_names tx_setup_arenas.
Lemma create_arena_sound {F}:@arena_env F create_arena_env.
Proof. exact(fold_arena_env _ _ (@tx_setup_arenas_sound F)). Qed.
Definition before_child:=before_mark selects_child creation_body.
Example child_prefix_plan:spine_check to_child selects_child selects_child creation_body=true /\
slot_route(strlit "msg")to_child creation_body=true /\arena_check create_arena_env before_child=true /\checked_writes before_child=true /\
create_arena_env(strlit "account_deployable")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Local Opaque guest_table guestAst evaluate before_child creation_body create_route.
End Qz515.

Module Qz516.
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
Lemma route_reaches {F} ds p(s:state 64 F) q t:follows_route ds p s q t ->reached p s q t.
Proof.
revert p s;induction ds as[|d rest IH];intros p s R;[destruct R as[<- <-];apply reached_root|].
destruct R as(b & u & _ & Edge & Tail);eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact(IH _ _ Tail)].
Qed.
Lemma collision_fallthrough {F}(s t:state 64 F):evaluate(If collision_guard collision_stores panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s collision_guard) as[[[w]| | ]|];try discriminate.
destruct(negb _);[intro E;exact(False_rect _ (return_never_normal collision_stores eq_refl s t E))|rewrite evaluate_eqn;intro E;injection E;auto].
Qed.
Definition deploy_cont:=Seq(If collision_guard collision_stores panLang.Skip)creation_call.
Lemma deployable_edge_checked:unique_route[binding_tail;seq_second](selects_frame(strlit "process_create_message"))create_branch creation_call.
Proof. exact(proj2(proj2(proj2(proj2(proj2(proj2 create_route_checked)))))). Qed.


Local Opaque guest_table guestAst evaluate route_body creation_call route_site.
End Qz516.

Module Qz517.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.

Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz180.
Lemma free_arm_result {F} (s t:state 64 F) tab free ret :
has_word s (strlit "t") tab -> has_word s (strlit "f") free ->
evaluate(free_arm,s)=(Some(panSem.Return ret),t) ->
ret=ValWord free /\ forall addr,addr<>(tab+n2w 72)%w -> memory t addr=memory s addr.
Proof.
intros T Fv E;destruct(returned_decl _ _ _ _ _ _ _ E) as (nodes & u & _ & Run & ->).
destruct(returned_decl _ _ _ _ _ _ _ Run) as (nf & v & Read & Writes & ->).
destruct(read_one_scalar _ _ _ Read) as (x & ->).
lazymatch type of Writes with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Te:has_word entry (strlit "t") tab /\ has_word entry (strlit "f") free).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Te as (Te & Fe).
assert (N:eval entry (Var Local(strlit "nf"))=Some(Val x)) by (unfold entry;cbn [eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(return_after_store _ _ _ _ _ _ Writes) as (z & Put & End).
pose proof(store_scalar_other _ _ _ _ _ _ (increment_eval _ _ _ (n2w 72) Te) N Put) as Other.
destruct(store_keeps_bindings _ _ _ _ Put) as [L _].
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L,Fe in End;destruct(_<=?_) in End;[injection End as <- <-|discriminate End].
split;[reflexivity|exact Other].
Qed.
Lemma allocate_free_node_result {F} (s t:state 64 F) tab free ret :
has_word s (strlit "t") tab -> memaddrs s (tab+n2w 72)%w -> gas_cell s tab 72=panSem.Word free ->
free<>n2w 0 -> evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord free /\ forall addr,addr<>(tab+n2w 72)%w -> memory t addr=memory s addr.
Proof.
intros T Dom Cell Nonzero Run;rewrite new_node_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (w & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Dom Cell) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord free) s) in *.
assert (Fv:has_word one (strlit "f") free) by apply bind_same.
assert (G:eval one free_node_test=Some(ValWord(n2w 1))).
{ cbn [free_node_test eval];rewrite Fv;cbn [ValWord word_cmp].
destruct(bool_decide (free=n2w 0)) eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]. }
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body;rewrite G in Body.
destruct(evaluate(free_arm,one)) as [[r|] endst] eqn:E;[injection Body as -> <-|exact(False_ind _ (free_arm_exits _ _ E))].
eapply (free_arm_result one endst tab free ret);[apply bind_other;[discriminate|exact T]|exact Fv|exact E].
Qed.
End Qz517.

Module Qz518.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Lemma grow_call_arrays {F} (s t:state 64 F) tab heap cap stride:
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_call,s)=(None,t) -> relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(grow_relocated_arrays entry u tab heap cap stride _ C ltac:(reflexivity) Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Import Qz186.
Import Qz517.
End Qz518.

Module Qz519.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz49 Qz5 Qz7f Qz1 Qzdb Qz157 Qz183 Qz162 Qz3c Qz153.
Open Scope N_scope.
Local Opaque evaluate.


Fixpoint initialize_node (fields:list (N*bool)) : prog 64 :=
match fields with
| [] => panLang.Return (Var Local(strlit "n"))
| (off,use_bit)::rest =>
Seq (Store (node_field_address (strlit "n") (n2w off))
(if use_bit then Var Local(strlit "bit") else panLang.Const(n2w 0))) (initialize_node rest)
end.

Definition internal_fields : list (N*bool) := [(0,false);(8,false);(16,false);(24,true)].



Lemma initialize_node_header {F} fields (s t:state 64 F) tab nodes order cap idx bit ret :
forallb (fun f => fst f <? 32) fields=true ->
array_ranges tab nodes order cap -> w2n idx<=cap ->
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx -> has_word s (strlit "bit") bit ->
evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ memaddrs t=memaddrs s /\ forall off,off<88 -> gas_cell t tab off=gas_cell s tab off.
Proof.
revert s;induction fields as [|[off use_bit] rest IH];intros s Checked R Id Nodes Ix Bit Run.
- cbn [initialize_node] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;
rewrite Ix in Run;destruct (_<=?_) in Run;[injection Run as <- <-;auto|discriminate Run].
- cbn [forallb fst] in Checked;apply andb_true_iff in Checked as [Small Checked];apply N.ltb_lt in Small.
cbn [initialize_node] in Run;destruct(return_after_store _ _ _ _ _ _ Run) as (u & Write & Tail).
assert (Off:w2n(n2w off:word 64)<32) by (rewrite w2n_n2w,N.mod_small;[exact Small|change (off<18446744073709551616);lia]).
assert (Fr:header_frame s u tab).
{ destruct use_bit.
- exact (leaf_node_header_store s u tab nodes order idx cap _ (Var Local(strlit "bit")) (panSem.Word bit) R Id Off Nodes Ix Bit Write).
- exact (leaf_node_header_store s u tab nodes order idx cap _ (panLang.Const(n2w 0)) (panSem.Word(n2w 0)) R Id Off Nodes Ix eq_refl Write). }
destruct Fr as (L & D & Header).
destruct (IH u Checked R Id ltac:(unfold has_word;rewrite L;exact Nodes)
ltac:(unfold has_word;rewrite L;exact Ix) ltac:(unfold has_word;rewrite L;exact Bit) Tail) as (Val & Dt & H).
split;[exact Val|split;[congruence|intros j B;rewrite H,Header by exact B;reflexivity]].
Qed.

Definition internal_after_alloc := match function_body guestFn_htab_new_internal with
| DecCall _ _ _ _ p => p | _ => panLang.Skip end.

Theorem internal_after_alloc_header {F} (s t:state 64 F) tab nodes order cap idx bit ret :
array_ranges tab nodes order cap -> w2n idx<=cap -> eval s (table_arg 40)=Some(ValWord nodes) ->
has_word s (strlit "n") idx -> has_word s (strlit "bit") bit ->
evaluate(internal_after_alloc,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\ memaddrs t=memaddrs s /\ forall off,off<88 -> gas_cell t tab off=gas_cell s tab off.
Proof.
intros R I Nodes Ix Bit Run.
change (evaluate(Dec (strlit "nodes") One (table_arg 40) (initialize_node internal_fields),s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & u & Read & Body & ->).
rewrite Nodes in Read;injection Read as <-.
eapply (initialize_node_header internal_fields (set_var (strlit "nodes") (ValWord nodes) s) u tab nodes order cap idx bit ret eq_refl R I);[| | |exact Body].
all:unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qz519.

Module Qz51a.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Section ReturnsLocal.
Context {F:Type} (key:decname).
Definition returns_local p:=forall (s t:state 64 F) w ret,has_word s key w ->
evaluate(p,s)=(Some(panSem.Return ret),t) -> ret=ValWord w.
Lemma return_local : returns_local (panLang.Return (Var Local key)).
Proof.
intros s t w ret I Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite I in Run;
destruct (_<=?_) in Run;[now injection Run|discriminate Run].
Qed.
Lemma declare_return_local k sh e p : k<>key -> returns_local p -> returns_local (Dec k sh e p).
Proof.
intros Other Tail s t w ret I Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & u & _ & E & _).
eapply (Tail (set_var k v s) u);[apply bind_other;[congruence|exact I]|exact E].
Qed.
Lemma store_return_local a e p : returns_local p -> returns_local (Seq (Store a e) p).
Proof.
intros Tail s t w ret I Run;destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & E).
eapply (Tail u t);[unfold has_word;rewrite (proj1(store_keeps_bindings _ _ _ _ Put));exact I|exact E].
Qed.
Lemma discard_return_local f args p : returns_local p -> returns_local (Seq (Call (Some(None,None)) f args) p).
Proof.
intros Tail s t w ret I Run.
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit (Call (Some(None,None)) f args) eq_refl) Run) as (u & C & E).
eapply (Tail u t);[unfold has_word;rewrite (discard_call_locals _ _ _ _ C);exact I|exact E].
Qed.
End ReturnsLocal.
Lemma leaf_after_node_returns_index {F}: @returns_local F (strlit "n") leaf_after_node.
Proof.
let p:=eval cbv [leaf_after_node leaf_copy copy_call leaf_after_copy function_body guestFn_htab_new_leaf panLang.body] in leaf_after_node in change (@returns_local F (strlit "n") p).
repeat first [apply declare_return_local;[discriminate|] |apply store_return_local|apply discard_return_local|apply return_local].
Qed.
End Qz51a.

Module Qz51b.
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
Import Qz519.
Fixpoint initialized_word (fields:list(N*bool))(nodes idx bit cell:word 64)(old:word_lab 64):word_lab 64:=
match fields with []=>old |(off,use_bit)::tl=>
initialized_word tl nodes idx bit cell
(if decide(cell=node_field_word nodes idx(n2w off)) then Word(if use_bit then bit else n2w 0) else old) end.
Theorem initialize_node_contents {F} fields (s t:state 64 F) nodes idx bit ret:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->has_word s(strlit "bit")bit ->
evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx /\forall cell,memory t cell=initialized_word fields nodes idx bit cell(memory s cell).
Proof.
revert s;induction fields as [|[off use_bit] tl IH];intros s Nodes Id Bit Run.
- cbn [initialize_node] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite Id in Run;destruct(_<=?_) in Run;[injection Run as <- <-;auto|discriminate Run].
- cbn [initialize_node] in Run;destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & Body).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Lu.
assert(V:eval s(if use_bit then Var Local(strlit "bit") else panLang.Const(n2w 0))=Some(ValWord(if use_bit then bit else n2w 0))) by(destruct use_bit;[exact Bit|reflexivity]).
destruct(stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ (n2w off) Nodes Id) V Put) as (_ & Written & Other).
destruct(IH u ltac:(unfold has_word;rewrite Lu;exact Nodes) ltac:(unfold has_word;rewrite Lu;exact Id) ltac:(unfold has_word;rewrite Lu;exact Bit) Body) as (Result & Mem).
split;[exact Result|intros cell;rewrite Mem;cbn [initialized_word];destruct(decide _) as [->|D];[rewrite Written|rewrite Other by exact D];reflexivity].
Qed.
Lemma node_offsets_diff nodes idx a b:a<32 ->b<32 ->a<>b ->
node_field_word nodes idx(n2w a)<>node_field_word nodes idx(n2w b).
Proof.
intros A B Diff Eq;unfold node_field_word in Eq;apply (proj1 (WORD_EQ_ADD_LCANCEL _ _ _)) in Eq;apply (proj1 (WORD_EQ_ADD_LCANCEL _ _ _)) in Eq.
apply(f_equal w2n) in Eq;rewrite !w2n_n2w in Eq;change(dimword 64) with 18446744073709551616 in Eq;rewrite !N.mod_small in Eq by lia;contradiction.
Qed.
Lemma checked_internal_field nodes idx bit old off:
off=0 \/off=8 \/off=16 \/off=24 ->
initialized_word internal_fields nodes idx bit (node_field_word nodes idx(n2w off)) old=Word(if off=?24 then bit else n2w 0).
Proof.
intros [O|[O|[O|O]]];subst off;cbn [initialized_word internal_fields];
repeat match goal with |-context[decide(?a = ?b)]=>let E:=fresh "Eq" in destruct(decide(a=b)) as [E|E];
first[reflexivity|contradiction|exfalso;eapply node_offsets_diff in E;[exact E|lia|lia|lia]|idtac] end;reflexivity.
Qed.
End Qz51b.

Module Qz51c.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Definition link_indices := map strlit ["ni";"nl";"n";"p"].
Definition link_bindings {F} (s:state 64 F) tab nodes cap :=
has_word s (strlit "t") tab /\ has_word s (strlit "nodes") nodes /\
forall k,List.In k link_indices -> exists i,has_word s k i /\ w2n i<=cap.

Lemma header_outside_nodes tab nodes cap i off field :
nodes_separate tab nodes cap -> w2n i<=cap -> w2n off<32 -> field<88 ->
(tab+n2w field)%w<>node_field_word nodes i off.
Proof.
intros (T & N & D) I O Hfield Eq;apply (f_equal w2n) in Eq;rewrite (bounded_node_field _ _ _ _ N I O) in Eq.
unfold word_add in Eq;rewrite !w2n_n2w in Eq;change (dimword 64) with 18446744073709551616 in *;
repeat rewrite N.mod_small in Eq by lia;lia.
Qed.
Section LinkEffects.
Variable field:N.
Hypothesis inside:field<88.
Hypothesis keep:field<>56.
Context {F:Type} (tab nodes:word 64) (cap:N) (layout:nodes_separate tab nodes cap).
Definition link_effect (p:prog 64) := forall (s t:state 64 F) r,
link_bindings s tab nodes cap -> evaluate(p,s)=(r,t) ->
(r=None \/ exists v,r=Some(panSem.Return v)) ->
gas_cell t tab field=gas_cell s tab field /\ (r=None -> locals t=locals s).

Lemma link_seq p q : link_effect p -> link_effect q -> link_effect (Seq p q).
Proof.
intros P Q s t r B Run Ok;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,s)) as [[result|] u] eqn:E.
- injection Run as <- <-;exact (P _ _ _ B E Ok).
- destruct(P _ _ _ B E (or_introl eq_refl)) as [Cell L];specialize(L eq_refl).
assert (Bu:link_bindings u tab nodes cap) by (unfold link_bindings,has_word in *;rewrite L;exact B).
destruct(Q _ _ _ Bu Run Ok) as [Cell' L'];split;[congruence|intros H;rewrite (L' H);exact L].
Qed.
Lemma link_if g p q : link_effect p -> link_effect q -> link_effect (If g p q).
Proof.
intros P Q s t r B Run Ok;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s g) as [[[w]| | ]|];try solve [injection Run as <- <-;split;[reflexivity|discriminate]].
destruct (negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma link_return e : link_effect (panLang.Return e).
Proof.
intros s t r B Run Ok;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct (eval s e);[destruct (_<=?_)|];injection Run as <- <-;split;[reflexivity|discriminate|reflexivity|discriminate|reflexivity|discriminate].
Qed.
Lemma link_node_write key off val :
List.In key link_indices -> List.In val link_indices -> w2n off<32 ->
link_effect (Store (node_field_address key off) (Var Local val)).
Proof.
intros Key Val Off s t r [Tab [Base B]] Run Ok.
destruct(B _ Key) as (i & I & Bound);destruct(B _ Val) as (w & W & _).
destruct Ok as [->|(v & ->)].
- split;[|intros _;exact(proj1(store_keeps_bindings _ _ _ _ Run))].
unfold gas_cell;eapply (store_scalar_other s t _ (Var Local val) _ (panSem.Word w));[exact(node_field_eval s key nodes i off Base I)|exact W|exact Run|].
pose proof(header_outside_nodes _ _ _ _ _ _ layout Bound Off inside);congruence.
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite (node_field_eval _ _ _ _ _ Base I) in Run;cbn [eval] in Run;rewrite W in Run;
cbn [ValWord flatten mem_stores] in Run;unfold mem_store in Run;destruct(classical_dec _) in Run;discriminate Run.
Qed.
Lemma link_root_write : link_effect (Store (Qz1.increment (strlit "t") (n2w 56)) (Var Local(strlit "ni"))).
Proof.
intros s t r [T [Base B]] Run Ok;destruct(B (strlit "ni") ltac:(cbn;auto)) as (w & W & _).
destruct Ok as [->|(v & ->)].
- split;[|intros _;exact(proj1(store_keeps_bindings _ _ _ _ Run))].
unfold gas_cell;eapply (store_scalar_other s t _ (Var Local(strlit "ni")) _ (panSem.Word w));
[exact(increment_eval s _ tab (n2w 56) T)|exact W|exact Run|].
intro E;apply offset_equal in E;[congruence|change (dimword 64) with 18446744073709551616;lia|change (dimword 64) with 18446744073709551616;lia].
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite (increment_eval s _ tab (n2w 56) T) in Run;cbn [eval] in Run;rewrite W in Run;
cbn [ValWord flatten mem_stores] in Run;unfold mem_store in Run;destruct(classical_dec _) in Run;discriminate Run.
Qed.
Definition relink_fields := match insertion_relink with Seq _ p=>p|_=>panLang.Skip end.
Lemma relink_fields_checked : link_effect relink_fields.
Proof.
let p:=eval cbv [relink_fields insertion_relink insertion_internal insertion_allocations site function_body guestFn_htab_set panLang.body] in relink_fields in change (link_effect p).
repeat first [apply link_seq |apply link_if |apply link_return |exact link_root_write |
lazymatch goal with |- link_effect (Store (Op Add [ _ ;Panop Mul [Var Local ?k;_];panLang.Const ?o]) (Var Local ?v)) =>
exact(link_node_write k o v ltac:(cbn;intuition) ltac:(cbn;intuition) ltac:(reflexivity)) end].
Qed.
End LinkEffects.

Theorem relink_table_field {F} (s t:state 64 F) tab nodes order cap pos field ret :
field<88 -> field<>56 ->
array_ranges tab nodes order cap -> has_word s (strlit "t") tab ->
eval s (table_arg 40)=Some(ValWord nodes) -> leaf_table_slot s tab field pos ->
(forall k,List.In k link_indices -> exists i,has_word s k i /\ w2n i<=cap) ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) -> leaf_table_slot t tab field pos.
Proof.
intros Inside Keep [Low [Room Limit]] T Read [D P] Ind Run.
change (evaluate(Seq (Assign Local(strlit "nodes") (table_arg 40)) relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn (Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct (is_valid_value _ _ _ _) in Run;try discriminate Run.
lazymatch type of Run with evaluate(_,?u)=_=>set (mid:=u) in * end.
assert (B:link_bindings mid tab nodes cap).
{ split;[apply bind_other;[discriminate|exact T]|split;[apply bind_same|]].
intros k InK;destruct (Ind k InK) as (i & I & Bound);exists i;split;[|exact Bound].
apply bind_other;[intro Eq;subst k;cbn in InK;intuition discriminate|exact I]. }
assert (Sep:nodes_separate tab nodes cap) by (unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
destruct(relink_fields_checked field Inside Keep tab nodes cap Sep mid t _ B Run (or_intror (ex_intro _ ret eq_refl))) as [Same _].
split;[rewrite (proj1(evaluate_invariants _ _ _ _ Run));exact D|rewrite Same;exact P].
Qed.
End Qz51c.

Module Qz51d.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a Qz15a.
Import Qz51b Qz51c.
Theorem leaf_mark_footprint {F} (s t:state 64 F) tab nodes idx bytes pos order ret :
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx ->
has_word s (strlit "klen") bytes -> has_word s (strlit "pos") pos ->
memaddrs s (tab+n2w 48)%w -> gas_cell s tab 48=panSem.Word order ->
let tag:=node_field_word nodes idx (n2w 24) in let ordinal:=order_slot order pos in
(tab+n2w 48)%w<>tag -> tag<>ordinal -> tag<>(tab+n2w 24)%w -> ordinal<>(tab+n2w 24)%w ->
evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
forall q,q<>tag ->q<>ordinal ->q<>(tab+n2w 24)%w ->memory t q=memory s q.
Proof.
intros T B I K P Dom Old tag ordinal Sep0 Sep1 Sep2 Sep3 E;rewrite leaf_mark_shape in E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & Mark & Tail).
assert (Bits:eval s key_bit_count=Some(ValWord(bytes*n2w 8)%w)) by (cbn [key_bit_count eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct (stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ (n2w 24) B I) Bits Mark) as (Mapped & Tag & Other).
destruct (store_keeps_bindings _ _ _ _ Mark) as (Lu & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Mark)) as Du.
assert (Tab:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Ord:eval u (table_arg 48)=Some(ValWord order)).
{ apply (header_read_at _ _ _ _ Tab);[rewrite Du;exact Dom|unfold gas_cell;rewrite Other by exact Sep0;exact Old]. }
assert (Pu:has_word u (strlit "pos") pos) by (unfold has_word;rewrite Lu;exact P).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Index & Tail2).
destruct (stored_word _ _ _ (Var Local(strlit "n")) _ _ (order_address_eval _ _ _ Ord Pu) Iu Index) as (_ & At & NotAt).
destruct (store_keeps_bindings _ _ _ _ Index) as (Lv & _).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv;exact Tab).
assert (Pv:has_word v (strlit "pos") pos) by (unfold has_word;rewrite Lv;exact Pu).
destruct (return_after_store _ _ _ _ _ _ Tail2) as (z & Count & End).
destruct (stored_word _ _ _ _ _ _ (increment_eval v _ _ (n2w 24) Tv) (increment_eval v _ _ (n2w 1) Pv) Count) as (_ & New & NotCount).
destruct (store_keeps_bindings _ _ _ _ Count) as (Lz & _).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite Lz,Lv,Lu,I in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate End].
intros q A B' C;change(memory z q=memory s q);rewrite NotCount,NotAt,Other by assumption;reflexivity.
Qed.
Lemma marked_position_survives {F} (s t:state 64 F) tab nodes idx bytes pos order cap ret:
array_ranges tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->
has_word s(strlit "klen")bytes ->has_word s(strlit "pos")pos ->leaf_table_slot s tab 48 order ->
node_link s nodes idx 16 pos -> evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
node_link t nodes idx 16 pos.
Proof.
intros R Ix P T B I K LP [D O] Pos Run.
destruct(leaf_allocation_separation _ _ _ _ _ _ R Ix P) as (A & B' & C & E & _).
pose proof(leaf_mark_footprint s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run) as Mem.
unfold node_link;rewrite Mem;[exact Pos|apply node_offsets_diff;[reflexivity|reflexivity|discriminate]| |].
- destruct R as (Low & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
intro Eq;apply(f_equal w2n) in Eq;rewrite (bounded_node_field nodes idx (n2w 16) cap ltac:(change(dimword 64) with 18446744073709551616;lia) Ix ltac:(reflexivity)) in Eq.
unfold order_slot,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64)) with 8 in Eq;change(w2n(n2w 16:word 64)) with 16 in Eq;change(dimword 64) with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply (count_outside_nodes tab nodes cap idx (n2w 16));[destruct R as (Lo & NR & OR);unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.
End Qz51d.

Module Qz51e.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a Qz15a Qz51d.
Theorem leaf_copy_final_fields {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes idx 24 (bytes*n2w 8)%w /\ memory t (order_slot order pos)=panSem.Word idx /\ node_link t nodes idx 16 pos.
Proof.
intros Layout Ix Bound T I K V (Dn & Mn) Count Ord Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_arg 40)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn Mn) in Read;injection Read as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
assert (B:has_word one (strlit "nodes") nodes) by apply bind_same.
assert (I1:has_word one (strlit "n") idx) by (apply bind_other;[discriminate|exact I]).
destruct (return_after_store _ _ _ _ _ _ Body) as (u & S0 & Tail).
pose proof (leaf_node_header_store one u tab nodes order idx cap (n2w 0) (Const(n2w 0)) _ Layout Ix ltac:(reflexivity) B I1 eq_refl S0) as F0.
destruct F0 as (Lu & Du & Hu).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite Lu;exact B).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I1).
assert (Vu:eval u (Var Local(strlit "value"))=Some(Val value)) by (cbn [eval];rewrite Lu;unfold one;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & S8 & More).
destruct (leaf_node_header_store u z tab nodes order idx cap (n2w 8) _ _ Layout Ix ltac:(reflexivity) Bu Iu Vu S8) as (Lz & Dz & Hz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ More) as (v & fin & Read & Writes & ->).
change (eval z (table_arg 24)=Some v) in Read.
assert (CountZ:leaf_table_slot z tab 24 pos).
{ destruct Count as (D & C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite (header_read_at _ _ _ _ Tz (proj1 CountZ) (proj2 CountZ)) in Read;injection Read as <-.
set (pre:=set_var (strlit "pos") (ValWord pos) z) in *.
assert (P:has_word pre (strlit "pos") pos) by apply bind_same.
assert (Bp:has_word pre (strlit "nodes") nodes) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Bu]).
assert (Ip:has_word pre (strlit "n") idx) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Iu]).
destruct (return_after_store _ _ _ _ _ _ Writes) as (endst & S16 & Mark).
destruct (leaf_node_header_store pre endst tab nodes order idx cap (n2w 16) (Var Local(strlit "pos")) _ Layout Ix ltac:(reflexivity) Bp Ip P S16) as (Le & De & He).
assert (OrdE:leaf_table_slot endst tab 48 order).
{ destruct Ord as (D & C);split;[rewrite De;change (memaddrs z (tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change (gas_cell z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Fields:ret=ValWord idx /\ valid_field fin nodes idx 24 (bytes*n2w 8)%w /\
memory fin (order_slot order pos)=panSem.Word idx /\ gas_cell fin tab 24=panSem.Word(pos+n2w 1)%w).
{ eapply (marked_leaf_in_arrays endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;
try exact(proj1 OrdE);try exact(proj2 OrdE);unfold has_word;rewrite Le;
first [exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first [exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]. }
split;[exact(proj1(proj2 Fields))|split;[exact(proj1(proj2(proj2 Fields)))|]].
change(node_link fin nodes idx 16 pos).
eapply(marked_position_survives endst fin tab nodes idx bytes pos order cap ret Layout Ix Bound);try exact Mark;try exact OrdE.
all:try (unfold has_word;rewrite Le;first [exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first [exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]).
exact(proj1(proj2(stored_word pre endst _ (Var Local(strlit "pos")) _ _ (node_field_eval pre _ _ _ (n2w 16) Bp Ip) P S16))).
Qed.
Theorem constructed_leaf_fields {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes idx 24 ((n2w size)*n2w 8)%w /\ memory t (order_slot order pos)=panSem.Word idx /\ node_link t nodes idx 16 pos.
Proof.
intros Code T I V (Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord) Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (len & last & Read & Tail & ->).
rewrite (header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
set (one:=set_var (strlit "klen") (ValWord(n2w size)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (w & fin & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T1 (proj1 Str) (proj2 Str)) in Read;injection Read as <-.
set (two:=set_var (strlit "stride") (ValWord(n2w stride)) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
assert (I2:has_word two (strlit "n") idx) by (repeat (apply bind_other;[discriminate|]);exact I).
assert (K2:has_word two (strlit "klen") (n2w size)) by (apply bind_other;[discriminate|apply bind_same]).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit leaf_copy eq_refl) Body) as (u & Copy & Stores).
assert (Id:has_word two (strlit "n") (n2w(w2n idx))) by (now rewrite n2w_w2n).
destruct (leaf_key_copy two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
exact (leaf_copy_final_fields u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores).
Qed.
Import Qz517 Qz17c.
End Qz51e.

Module Qz51f.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.

Definition heap_node_limit:N:=(w2n heap_limit-88)/40-1.
Example reflected_heap_node_limit:heap_node_limit=73819747.
Proof. vm_compute;reflexivity. Qed.
Lemma table_array_capacity tab nodes order cap:array_ranges tab nodes order cap ->cap<=heap_node_limit.
Proof.
intros (Header & Nodes & Order);change(w2n order+(cap+1)*8<=2952790016) in Order;rewrite reflected_heap_node_limit;lia.
Qed.
End Qz51f.

Module Qz520.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a Qz15a.
Import Qz51e Qz51f.
Definition singleton_table {F} (t:state 64 F) tab pos size cap (idx:word 64) :=
exists nodes order capacity,cap<=capacity /\ capacity<=heap_node_limit /\ w2n idx<=capacity /\
array_ranges tab nodes order capacity /\ leaf_table_slot t tab 24 (pos+n2w 1)%w /\
leaf_table_slot t tab 40 nodes /\ leaf_table_slot t tab 48 order /\ leaf_table_slot t tab 56 idx /\
memory t (order_slot order pos)=panSem.Word idx /\
ordered_nodes t nodes (n2w(size*8)) (fun i=>i=idx) (fun _=>n2w(size*8)).

Lemma publish_allocated_leaf {F} (s t:state 64 F) tab idx nodes order pos size cap capacity ret:
cap<=capacity -> array_ranges tab nodes order capacity -> w2n idx<=capacity -> w2n pos<=capacity ->
has_word s (strlit "t") tab -> has_word s (strlit "nl") idx ->
leaf_table_slot s tab 24 (pos+n2w 1)%w -> leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 48 order ->
valid_field s nodes idx 24 (n2w(size*8)) -> memory s (order_slot order pos)=panSem.Word idx ->
evaluate(publish_leaf,s)=(Some(panSem.Return ret),t) -> singleton_table t tab pos size cap idx.
Proof.
intros Mon R Bound P T I Count Nodes Ord Tag Entry Run.
pose proof (leaf_allocation_separation _ _ _ _ _ _ R Bound P) as (_ & _ & _ & _ & Apart).
pose proof (publish_singleton _ _ _ _ _ _ _ T I Tag Apart Run) as (_ & Root & Tree).
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "nl")) _ _ (increment_eval _ _ _ (n2w 56) T) I Put) as (Valid & _ & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
pose proof(proj1(evaluate_invariants _ _ _ _ Put)) as Dom.
assert(Keep:forall off val,off<56 -> leaf_table_slot s tab off val ->leaf_table_slot u tab off val).
{ intros off val Small [D Cell];split;[rewrite Dom;exact D|unfold gas_cell;rewrite Other;[exact Cell|]].
intro Eq;apply offset_equal in Eq;[lia|change(dimword 64) with 18446744073709551616;lia|reflexivity]. }
exists nodes,order,capacity;split;[exact Mon|split;[exact(table_array_capacity _ _ _ _ R)|split;[exact Bound|split;[exact R|]]]].
split;[exact(Keep 24 _ ltac:(reflexivity) Count)|split;[exact(Keep 40 _ ltac:(reflexivity) Nodes)|split;[exact(Keep 48 _ ltac:(reflexivity) Ord)|]]].
split;[split;[change(memaddrs u (tab+n2w 56)%w);rewrite Dom;exact Valid|exact Root]|split;[|exact Tree]].
change(memory u (order_slot order pos)=panSem.Word idx);rewrite Other;[exact Entry|];intro Eq;apply (f_equal w2n) in Eq.
destruct R as (Lo & NodeRoom & OrderRoom);change(w2n heap_limit) with 2952790016 in OrderRoom.
unfold order_slot,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;
change(w2n(n2w 8:word 64)) with 8 in Eq;
change(dimword 64) with 18446744073709551616 in *;repeat rewrite N.mod_small in Eq by lia;lia.
Qed.
End Qz520.

Module Qz521.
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
Import Qz3 Qz1 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d Qzdb.
Open Scope N_scope.
Import Qz15d Qz4b Qz63 Qz3c Qz5 Qz64 Qz15c.
Local Opaque evaluate guest_table.
Import Qz162.
Lemma heap_bind_exact_next {F} k e q (s t:state 64 F) p bytes ret:
code s=guest_table -> heap_ptr_at s p -> w2n p<=w2n heap_limit -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One (strlit "alloc") [e] q,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) next,next=heap_next p bytes /\locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=guest_table /\ heap_ptr_at entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n heap_limit /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t.
Proof.
intros C Hp Fit V E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & final & A & L & Alloc & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct (heap_alloc_return st z bytes val C ltac:(reflexivity) Alloc)
as (base & Start & Room & Lim & -> & Mem & G) end.
change (heap_ptr_at s base) in Start;unfold heap_ptr_at in Start,Hp;rewrite Hp in Start;injection Start as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(heap_next p bytes) end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans (evaluate_code_invariant _ _ _ _ Alloc) C).
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
End Qz521.

Module Qz522.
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
Import Qz3 Qz1 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d Qzdb.
Open Scope N_scope.
Import Qz15d Qz4b Qz63 Qz3c Qz5 Qz64 Qz15c.
Local Opaque evaluate guest_table.
Import Qz162.
Fixpoint header_stores (fs:list (N*exp 64)) (q:prog 64):=match fs with
| []=>q | (off,e)::tail=>Seq(write_field off e)(header_stores tail q) end.
Fixpoint header_values {F} (s:state 64 F) (fs:list (N*exp 64)) (ws:field_writes):Prop:=
match fs,ws with
| [],[]=>True
| (off,e)::tail,(j,w)::rest=>off=j /\ (forall u:state 64 F,locals u=locals s -> eval u e=Some(ValWord w)) /\ header_values s tail rest
| _,_=>False end.
Import Qz163 Qz521.
End Qz522.

Module Qz523.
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
Import Qz3 Qz1 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d Qzdb.
Open Scope N_scope.
Import Qz15d Qz4b Qz63 Qz3c Qz5 Qz64 Qz15c.
Local Opaque evaluate guest_table.
Import Qz162.
Import Qz163 Qza5 Qz49.
Import Qz522 Qz521.
Definition table_stride (len:word 64):=word_and (len+(n2w 7+n2w 0))%w (n2w 0-n2w 8)%w.
Definition initial_node_array tab len (raw:word 64):=heap_next(heap_next tab (n2w 88))(n2w(N.max 2 (w2n raw)+1)*table_stride len)%w.
End Qz523.

Module Qz524.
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
Import Qz3 Qz1 Qz7f Qz153 Qz157 Qz159 Qz15a Qz15b Qz4c Qz4d Qzdb.
Open Scope N_scope.
Import Qz15d Qz4b Qz63 Qz3c Qz5 Qz64 Qz15c.
Local Opaque evaluate guest_table.
Import Qz162.
Import Qz163 Qza5 Qz49.
Import Qz522 Qz521.
Import Qz523.
Theorem initialized_stride_field {F} (s t:state 64 F) tab keys len stride raw cap ret:
code s=guest_table -> heap_ptr_at s keys -> w2n tab+88<=w2n keys -> w2n keys<=w2n heap_limit ->
has_word s (strlit "t") tab -> has_word s (strlit "key_len") len -> has_word s (strlit "stride") stride ->
has_word s (strlit "cap") raw -> has_word s (strlit "ncap") (n2w cap) -> (cap+1)*32<dimword 64 ->
evaluate(init_table_fields,s)=(Some(panSem.Return ret),t) -> gas_cell t tab 8=panSem.Word stride.
Proof.
intros C Hp HFit Fit T L S R K Small Run.
assert (Values:Qz163.header_values s basic_fields (basic_words len stride raw)).
{ unfold basic_fields,basic_words;cbn [Qz163.header_values];repeat split;intros u Lu;cbn [eval];rewrite ?Lu;assumption || reflexivity. }
destruct (header_stores_run s tab _ _ _ Values s t ret eq_refl T Run) as (u & Lu & Gu & Cu & Init & KeyRun).
assert (bytes:eval u key_array_size=Some(ValWord((n2w(cap+1))*stride)%w)).
{ cbn [key_array_size eval extra.OPT_MMAP];rewrite Lu,K,S;change (Some(ValWord(((n2w cap:word 64)+(n2w 1+n2w 0))*stride)%w)=Some(ValWord(n2w(cap+1)*stride)%w));rewrite (proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert (Hu:heap_ptr_at u keys) by (unfold heap_ptr_at;rewrite Gu;exact Hp).
destruct (heap_bind_range _ _ _ _ _ _ _ _ (eq_trans Cu C) Hu Fit bytes KeyRun)
as (v & last & nodes & Lv & Mv & Cv & Nv & KeyRoom & NodeFit & Stores & End).
assert (Tv:has_word v (strlit "t") tab /\ has_word v (strlit "keys") keys /\ has_word v (strlit "ncap") (n2w cap)).
{ unfold has_word;rewrite Lv,!FLOOKUP_UPDATE,Lu;auto. }
destruct Tv as (Tv & Key & Kv);destruct (return_after_store _ _ _ _ _ _ Stores) as (z & Put & Tail).
destruct (stored_word _ _ _ (Var Local(strlit "keys")) _ _ (increment_eval v _ _ (n2w 32) Tv) Key Put) as (_ & KeySlot & Old).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lz & Gz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz;exact Tv).
assert (Kz:has_word z (strlit "ncap") (n2w cap)) by (unfold has_word;rewrite Lz;exact Kv).
assert (Nz:heap_ptr_at z nodes) by (unfold heap_ptr_at;rewrite Gz;exact Nv).
destruct (allocate_arrays_result z last tab nodes cap ret (eq_trans (evaluate_code_invariant _ _ _ _ Put) Cv) Tz Kz Nz ltac:(lia) NodeFit Small Tail)
as (order & -> & Ranges & No & Or & Root & Next & Free & Capacity & Lower).
unfold gas_cell in *;rewrite <-End,Lower by reflexivity;rewrite Old,Mv,Init,read_written_offset;try reflexivity;try solve [repeat constructor];
intro Eq;apply offset_equal in Eq;try reflexivity;discriminate.
Qed.
Theorem constructor_stride_field {F} (s t:state 64 F) tab len raw ret :
code s=guest_table -> heap_ptr_at s tab -> w2n tab<=w2n heap_limit ->
has_word s (strlit "key_len") len -> has_word s (strlit "cap") raw ->
(N.max 2 (w2n raw)+1)*32<dimword 64 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 8=Word(table_stride len).
Proof.
intros C Hp Fit Key Cap Small E.
destruct (heap_bind_exact_next _ (Const(n2w 88)) _ _ _ _ (n2w 88) _ C Hp Fit eq_refl E)
as (entry & final & keys & Exact & L & M & Cu & Hu & Room & Limit & Tail & End).
change (w2n tab+88<=w2n keys) in Room.
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & u & V & T & ->).
assert(Le:has_word entry(strlit "key_len")len) by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Key).
cbn [eval extra.OPT_MMAP] in V;rewrite Le in V;change(Some(ValWord(table_stride len))=Some v) in V;injection V as <-.
destruct (returned_decl _ _ _ _ _ _ _ T) as (v & z & Vc & Guard & ->).
cbn [eval set_var set_locals locals] in Vc;rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE,Cap in Vc;injection Vc as <-.
lazymatch type of Guard with evaluate(_,?st)=_=>set (before:=st) in Guard end.
assert (Ncap:has_word before (strlit "ncap") raw) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Guard.
cbn [evaluate_body eval] in Guard;rewrite Ncap in Guard;cbn [ValWord word_cmp] in Guard;rewrite word_lo_w2n in Guard.
change (w2n(n2w 2:word 64)) with 2 in Guard.
assert (Result:gas_cell z tab 8=Word(table_stride len)).
{ destruct (N.ltb_spec (w2n raw) 2) as [Low|High] in Guard.
- cbn [negb] in Guard.
rewrite (evaluate_eqn (Assign _ _ _)) in Guard;cbn [evaluate_body eval] in Guard.
lazymatch type of Guard with context [is_valid_value ?x ?y ?z ?w]=>destruct (is_valid_value x y z w) in Guard end;try discriminate Guard.
eapply (initialized_stride_field _ _ tab keys len (table_stride len) raw (N.max 2 (w2n raw)));try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_kvar set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_l by lia;reflexivity.
- rewrite (evaluate_eqn panLang.Skip) in Guard.
eapply (initialized_stride_field before _ tab keys len (table_stride len) raw (N.max 2 (w2n raw)));try exact Guard;try exact Small;try exact Hu;try exact Cu;try assumption;
unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,?L,?FLOOKUP_UPDATE;
try reflexivity;try assumption;rewrite N.max_r by lia;rewrite n2w_w2n;reflexivity. }
unfold gas_cell in *;rewrite <-End;exact Result.
Qed.
End Qz524.

Module Qz525.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Theorem fresh_insert_layout {F} (s:state 64 F) tab size stride cap :
mapped s -> sourceBase<=w2n tab -> w2n tab mod 8=0 ->
fresh_heap_table s tab (n2w size) cap -> gas_cell s tab 8=panSem.Word(n2w stride) ->
size<=stride -> (cap+1)*stride<dimword 64 -> cap+1<dimword 64 ->
exists keys nodes order,insertion_table_layout s tab keys nodes order (n2w 0) size stride cap /\
node_header s tab (n2w 0) (n2w 1) cap stride /\root_known_empty s tab.
Proof.
intros [_ Dom] Low Al (ns & ord & R & Len & Count & Nodes & Ord & Root & Next & Free & Cap & ks & st & Str & Keys & KL & KR) S Width Fit Small.
rewrite S in Str;injection Str as <-.
assert (StrideSmall:stride<dimword 64) by nia.
unfold word_mul in KR;rewrite !w2n_n2w in KR;rewrite (N.mod_small _ _ Small),(N.mod_small _ _ StrideSmall),(N.mod_small _ _ Fit) in KR.
destruct R as (NL & NR & OR).
assert(D:forall off,off<88 -> off mod 8=0 -> memaddrs s (tab+n2w off)%w).
{ intros;rewrite Dom;apply heap_header_mapped;try assumption;lia. }
exists ks,ns,ord;split.
- unfold insertion_table_layout,leaf_table_slot,array_ranges;repeat first [assumption|solve[change(0<=cap);lia]|solve[apply D;reflexivity]|split].
- split;[|exact Root];intros off w [Eq|[Eq|[Eq|Eq]]];injection Eq as -> ->;split;try assumption;apply D;reflexivity.
Qed.
Theorem constructor_insert_layout {F} (s t:state 64 F) tab size stride cap ret :
mapped s ->heap_ptr_at s tab ->sourceBase<=w2n tab ->w2n tab<=w2n heap_limit -> w2n tab mod 8=0 ->
has_word s(strlit "key_len")(n2w size) ->has_word s(strlit "cap")(n2w cap) ->
2<=cap -> (cap+1)*32<dimword 64 -> table_stride(n2w size)=n2w stride ->
size<=stride -> (cap+1)*stride<dimword 64 ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\ exists keys nodes order,insertion_table_layout t tab keys nodes order (n2w 0) size stride cap /\
node_header t tab (n2w 0) (n2w 1) cap stride /\ root_known_empty t tab.
Proof.
intros M Hp Low Hi Al K C Min Fit Str Width Space Run.
assert (Cap:N.max 2 (w2n(n2w cap:word 64))=cap) by (rewrite w2n_n2w,N.mod_small,N.max_r by lia;reflexivity).
assert(Small:(N.max 2 (w2n(n2w cap:word 64))+1)*32<dimword 64) by (rewrite Cap;exact Fit).
destruct(fresh_heap_table_constructor s t tab (n2w size) (n2w cap) ret (proj1 M) Hp Hi K C Small Run) as [R Fresh].
rewrite Cap in Fresh;split;[exact R|].
pose proof(constructor_stride_field s t tab _ _ ret (proj1 M) Hp Hi K C Small Run) as S;rewrite Str in S.
exact(fresh_insert_layout t tab size stride cap (mapped_preserved _ _ _ _ Run M) Low Al Fresh S Width Space ltac:(lia)).
Qed.
End Qz525.

Module Qz526.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Lemma in_capacity_node_globals {F} (s t:state 64 F) tab next cap ret :
code s=guest_table -> has_word s (strlit "t") tab -> unused_node_header s tab next cap -> w2n next<=w2n cap ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) -> globals t=globals s.
Proof.
intros C T Fields Bound Run.
destruct (Fields _ _ (or_introl eq_refl)) as (Df & Mf).
destruct (Fields _ _ (or_intror(or_introl eq_refl))) as (Dn & Mn).
destruct (Fields _ _ (or_intror(or_intror eq_refl))) as (Dc & Mc).
destruct (returned_decl _ _ _ _ _ _ _ Run) as (f & last & Read & Body & ->).
change (eval s (table_arg 72)=Some f) in Read.
rewrite (header_read_at s tab 72 _ T Df Mf) in Read;injection Read as <-.
set (u:=set_var (strlit "f") (ValWord(n2w 0)) s) in *.
assert (Tu:has_word u (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Fz:eval u free_node_test=Some(ValWord(n2w 0))).
{ cbn [free_node_test eval];unfold u;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
apply (skipped_guard _ _ _ _ _ _ Fz) in Body.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & last2 & Read & Tail & ->).
change (eval u (table_arg 64)=Some v) in Read.
rewrite (header_read_at u tab 64 next Tu Dn Mn) in Read;injection Read as <-.
set (v:=set_var (strlit "next") (ValWord next) u) in *.
assert (Tv:has_word v (strlit "t") tab) by (apply bind_other;[discriminate|exact Tu]).
assert (NoGrow:eval v grow_node_test=Some(ValWord(n2w 0))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at v tab 80 cap Tv Dc Mc);unfold v;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct (decide (strlit "next"=strlit "next")) as [_|Bad];[|contradiction];cbn [ValWord word_cmp]. rewrite word_lo_w2n;destruct (N.ltb_spec (w2n cap) (w2n next));[lia|reflexivity]. }
apply (skipped_guard _ _ _ _ _ _ NoGrow) in Tail.
exact(globals_check_sound _ copy_globals_env node_finish eq_refl v _ _ C Tail).
Qed.
Lemma finish_leaf_layout {F} (s t:state 64 F) tab leaf free next size stride keys nodes order pos cap value ret :
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") leaf ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) -> node_header s tab free next cap stride ->
insertion_table_layout s tab keys nodes order pos size stride cap -> w2n leaf<=cap -> w2n pos<cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord leaf /\ globals t=globals s /\ node_header t tab free next cap stride /\
insertion_table_layout t tab keys nodes order (pos+n2w 1)%w size stride cap.
Proof.
intros C T I V Head Layout Ix P Run.
pose proof Layout as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
assert(Lp:leaf_array_layout s tab leaf size stride keys nodes order pos cap).
{ assert(Times:w2n leaf*stride<=cap*stride) by (apply N.mul_le_mono_r;exact Ix).
unfold leaf_array_layout;repeat first[assumption|split|lia]. }
destruct(leaf_construction_header_result s t tab leaf size stride keys nodes order pos cap value ret C T I V Lp Run) as (New & Frame).
assert(Keep:forall off w,off+8<=88 -> off<>24 -> leaf_table_slot s tab off w -> leaf_table_slot t tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run))|rewrite Frame by assumption];assumption. }
split;[exact(leaf_after_node_returns_index s t leaf ret I Run)|split;[exact(globals_check_sound _ copy_globals_env leaf_after_node eq_refl s t _ C Run)|split]].
- intros off w Case;apply Keep;[destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
- assert(Succ:w2n(pos+n2w 1)%w=w2n pos+1) by (unfold word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|change(w2n pos+1<dimword 64);lia]).
unfold insertion_table_layout;repeat first [assumption|solve[eapply Keep;[lia|discriminate|assumption]]|split|lia].
Qed.
Theorem in_capacity_leaf_layout {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\ globals t=globals s /\ node_header t tab (n2w 0) (next+n2w 1)%w cap stride /\
insertion_table_layout t tab keys nodes order (pos+n2w 1)%w size stride cap.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(in_capacity_node_globals entry z tab next (n2w cap) id (proj1 M) eq_refl H Ixw Node) as Gz.
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:node_header pre tab (n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next (or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
destruct(finish_leaf_layout pre fin tab next (n2w 0) (next+n2w 1)%w size stride keys nodes order pos cap value ret
Cp Tp (bind_same _ _ _) Vp HeadP LayoutP Ix P Tail) as (Id & Gl & Hf & Lf).
split;[exact Id|split;[change(globals fin=globals s);rewrite Gl;exact Gz|split;assumption]].
Qed.
End Qz526.

Module Qz527.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz51b Qz526.
Theorem unused_internal_words {F} (s t:state 64 F) tab nodes next cap bit ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next cap ->w2n next<=w2n cap ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\forall a,memory t a=initialized_word internal_fields nodes next bit a
(if decide(a=(tab+n2w 64)%w) then Word(next+n2w 1)%w else memory s a).
Proof.
intros C T Bit Head Bound Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocate_unused_node entry z tab next cap id eq_refl Head Bound Call) as (-> & Count & Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 64)%w) by(intro Eq;pose proof(proj1(offset_equal tab 40 64 ltac:(reflexivity) ltac:(reflexivity)) Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & last & Get & Init & ->);change(eval pre(table_arg 40)=Some v) in Get;rewrite Read in Get;injection Get as <-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st) in Init end.
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
assert(Np:has_word pre(strlit "n")next) by apply bind_same.
destruct(initialize_node_contents internal_fields stores last nodes next bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact Np]) ltac:(apply bind_other;[discriminate|exact Bp]) Init) as (-> & Mem).
split;[reflexivity|intros a];change(memory(last) a=initialized_word internal_fields nodes next bit a (if decide(a=(tab+n2w 64)%w) then Word(next+n2w 1)%w else memory s a));rewrite Mem;change(memory stores a) with (memory z a).
destruct(decide(a=(tab+n2w 64)%w)) as [->|Ne];[unfold gas_cell in Count;rewrite Count|rewrite Unchanged by exact Ne];reflexivity.
Qed.
End Qz527.

Module Qz528.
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
Fixpoint scalar_writes (p:prog 64):option(list(exp 64*mlstring)) :=
match p with
|Seq a b|If _ a b=>match scalar_writes a,scalar_writes b with
|Some l,Some h=>Some(l++h)%list|_,_=>None end
|panLang.Store addr (Var Local k)=>Some[(addr,k)]
|panLang.Return _|panLang.Skip=>Some []|_=>None end.

Theorem scalar_writes_sound {F} p:
forall writes,scalar_writes p=Some writes ->forall(s t:state 64 F) r (P:word 64->word 64->Prop),
(forall (u:state 64 F) a k,locals u=locals s ->List.In(a,k) writes ->
exists dest w,eval u a=Some(ValWord dest) /\has_word u k w /\P dest w) ->
evaluate(p,s)=(r,t) ->
(forall cell,memory t cell=memory s cell \/exists w,memory t cell=Word w /\ P cell w) /\
(r=None ->locals t=locals s).
Proof.
induction p;cbn [scalar_writes];intros writes Q st fin out P Facts Run;try discriminate Q.
- rewrite evaluate_eqn in Run;injection Run as <- <-;split;[intro;left;reflexivity|auto].
- destruct e0;try discriminate Q;destruct v;try discriminate Q;injection Q as <-.
destruct(Facts st e _ eq_refl (or_introl eq_refl)) as (addr & w & A & W & Allowed).
rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite A,W in Run.
cbn [ValWord flatten mem_stores] in Run;unfold mem_store in Run;destruct(classical_dec _);injection Run as <- <-;split;try(intro;reflexivity).
+ intro cell;cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [Eq|Diff];[subst;right;exists w;auto|left;reflexivity].
+ intro;left;reflexivity.
- destruct(scalar_writes p1) as [l|] eqn:A;[|discriminate Q];destruct(scalar_writes p2) as [h|] eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as [rr u] eqn:L.
destruct(IHp1 l eq_refl st u rr P ltac:(intros;apply Facts;[assumption|apply List.in_or_app;auto]) L) as (First & Loc).
destruct rr as [v|];[injection Run as <- <-;auto|specialize(Loc eq_refl)].
destruct(IHp2 h eq_refl u fin out P ltac:(intros;apply Facts;[congruence|apply List.in_or_app;auto]) Run) as (Last & More).
split;[intro cell;destruct(Last cell) as [E|W];[rewrite E;apply First|right;exact W]|intro E;rewrite(More E);exact Loc].
- destruct(scalar_writes p1) as [l|] eqn:A;[|discriminate Q];destruct(scalar_writes p2) as [h|] eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval st e) as [[[w]| | ]|];try(injection Run as <- <-;split;[intro;left;reflexivity|auto]).
destruct(negb _);[apply(IHp1 l eq_refl st fin out P)|apply(IHp2 h eq_refl st fin out P)];try exact Run;
intros;apply Facts;[assumption|apply List.in_or_app;auto|assumption|apply List.in_or_app;auto].
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval st e);[destruct(_<=?_)|];injection Run as <- <-;split;[intro;left;reflexivity|auto|intro;left;reflexivity|auto|intro;left;reflexivity|auto].
all:discriminate.
Qed.
End Qz528.

Module Qz529.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz528 Qz51c.
Definition relink_write_terms:list(exp 64*mlstring):=[
(node_field_address (strlit "ni")(n2w 0),strlit "p");
(node_field_address (strlit "nl")(n2w 0),strlit "ni");
(node_field_address (strlit "n")(n2w 0),strlit "ni");
(node_field_address (strlit "ni")(n2w 8),strlit "nl");
(node_field_address (strlit "ni")(n2w 16),strlit "n");
(node_field_address (strlit "ni")(n2w 8),strlit "n");
(node_field_address (strlit "ni")(n2w 16),strlit "nl");
(Qz1.increment (strlit "t")(n2w 56),strlit "ni");
(node_field_address (strlit "p")(n2w 8),strlit "ni");
(node_field_address (strlit "p")(n2w 16),strlit "ni")].
Example checked_relink_terms:scalar_writes relink_fields=Some relink_write_terms.
Proof. vm_compute;reflexivity. Qed.

Definition relink_word_pairs (tab nodes ni nl n p:word 64):list(word 64*word 64):=[
(node_field_word nodes ni(n2w 0),p);
(node_field_word nodes nl(n2w 0),ni);
(node_field_word nodes n(n2w 0),ni);
(node_field_word nodes ni(n2w 8),nl);
(node_field_word nodes ni(n2w 16),n);
(node_field_word nodes ni(n2w 8),n);
(node_field_word nodes ni(n2w 16),nl);
((tab+n2w 56)%w,ni);
(node_field_word nodes p(n2w 8),ni);
(node_field_word nodes p(n2w 16),ni)].
Theorem relink_value_footprint {F} (s t:state 64 F) tab nodes ni nl n p r:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(relink_fields,s)=(r,t) ->forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(relink_word_pairs tab nodes ni nl n p).
Proof.
intros T Nodes I Leaf Sub Parent Run.
refine(proj1(scalar_writes_sound relink_fields _ checked_relink_terms s t r _ _ Run)).
intros u a k Loc In;unfold relink_write_terms in In;cbn [List.In] in In.
assert(B:forall key v,has_word s key v->has_word u key v) by(unfold has_word;intros;rewrite Loc;assumption).
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply node_field_eval;apply B;eassumption|apply increment_eval;apply B;exact T]|split;[apply B;eassumption|unfold relink_word_pairs;cbn [List.In];tauto]].
Qed.
End Qz529.

Module Qz52a.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz51e Qz526 Qz15a.
Theorem in_capacity_leaf_fields {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes next 24 (n2w(size*8)) /\ memory t (order_slot order pos)=panSem.Word next /\ node_link t nodes next 16 pos.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(in_capacity_node_globals entry z tab next (n2w cap) id (proj1 M) eq_refl H Ixw Node) as Gz.
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:node_header pre tab (n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next (or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Ready:leaf_array_layout pre tab next size stride keys nodes order pos cap).
{ destruct LayoutP as (R & KL & KR & W & S & L & StrideSlot & KeySlot & NodeSlot & LengthSlot & OrderSlot).
assert(Times:w2n next*stride<=cap*stride) by (apply N.mul_le_mono_r;exact Ix).
unfold leaf_array_layout;repeat first[assumption|split|lia]. }
pose proof(constructed_leaf_fields pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Ready Tail) as Result.
rewrite word_mul_n2w in Result;exact Result.
Qed.
End Qz52a.

Module Qz52b.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a Qz15a.
Import Qz51e Qz51f.
Import Qz520 Qz52a Qz526 Qz51c.
Definition ready_singleton {F} (t:state 64 F) tab keys nodes order pos idx size stride cap :=
insertion_table_layout t tab keys nodes order (pos+n2w 1)%w size stride cap /\
node_header t tab (n2w 0) (idx+n2w 1)%w cap stride /\ leaf_table_slot t tab 56 idx /\
ordered_nodes t nodes (n2w(size*8)) (fun i=>i=idx) (fun _=>n2w(size*8)) /\
memory t (order_slot order pos)=panSem.Word idx /\ node_link t nodes idx 16 pos.
Lemma publish_ready {F} (s t:state 64 F) tab keys nodes order pos idx size stride cap ret :
has_word s(strlit "t")tab -> has_word s(strlit "nl")idx -> w2n idx<=cap -> w2n pos<=cap ->
insertion_table_layout s tab keys nodes order (pos+n2w 1)%w size stride cap ->
node_header s tab (n2w 0) (idx+n2w 1)%w cap stride ->
valid_field s nodes idx 24 (n2w(size*8)) ->memory s(order_slot order pos)=panSem.Word idx -> node_link s nodes idx 16 pos ->
evaluate(publish_leaf,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\ ready_singleton t tab keys nodes order pos idx size stride cap.
Proof.
intros T I Ix P Layout Head Tag Entry Back Run.
destruct Layout as (R & KL & KR & PC & Width & L & S & K & N & C & O).
destruct(publish_allocated_leaf s t tab idx nodes order pos size cap cap ret ltac:(lia) R Ix P T I C N O Tag Entry Run)
as (ns & ord & capacity & _ & _ & _ & _ & _ & NewN & NewO & Root & Order & Tree).
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "nl")) _ _ (increment_eval _ _ _ (n2w 56) T) I Put) as (_ & _ & Other).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
assert(Keep:forall off w,off<88 ->off<>56 ->leaf_table_slot s tab off w ->leaf_table_slot u tab off w).
{ intros off w B D [Valid Old];split;[rewrite(proj1(evaluate_invariants _ _ _ _ Put));exact Valid|unfold gas_cell;rewrite Other;[exact Old|]].
intro Eq;apply offset_equal in Eq;[contradiction|change(dimword 64) with 18446744073709551616;lia|reflexivity]. }
pose proof(proj2(Keep 40 nodes ltac:(reflexivity) ltac:(discriminate) N)) as CN.
pose proof(proj2(Keep 48 order ltac:(reflexivity) ltac:(discriminate) O)) as CO.
change (leaf_table_slot u tab 40 ns) in NewN;change (leaf_table_slot u tab 48 ord) in NewO.
destruct NewN as [_ EN];destruct NewO as [_ EO];rewrite CN in EN;rewrite CO in EO;injection EN as <-;injection EO as <-.
split;[exact(proj2(store_keeps_bindings _ _ _ _ Put))|].
split;[unfold insertion_table_layout;repeat first[assumption|solve[eapply Keep;[reflexivity|discriminate|assumption]]|split]|].
assert(Apart:(tab+n2w 56)%w<>node_field_word nodes idx (n2w 16)).
{ apply(header_outside_nodes tab nodes cap idx (n2w 16) 56);[destruct R as (Lo & NR & OR);unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|reflexivity]. }
assert(BackU:node_link u nodes idx 16 pos) by (unfold node_link;rewrite Other by congruence;exact Back).
split;[|exact(conj Root (conj Tree (conj Order BackU)))].
intros off w Case;apply Keep;[destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];reflexivity|
destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];discriminate|apply Head;exact Case].
Qed.
Lemma first_insert_ready {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(first_insert_arm,s)=(Some(panSem.Return ret),t) -> globals t=globals s /\ ready_singleton t tab keys nodes order pos idx size stride cap.
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).

cbn [extra.OPT_MMAP eval] in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as <-|discriminate].
assert (Fn:FLOOKUP guest_table(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_new_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L.
rewrite (proj1 M),Fn in L.
destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(in_capacity_leaf_layout entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as (Id & G & H & Lay).
destruct(in_capacity_leaf_fields entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call) as (Tag & Order & Back).
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
destruct(publish_ready pre u tab keys nodes order pos idx size stride cap ret ltac:(apply bind_other;[discriminate|exact T]) (bind_same _ _ _) Ix ltac:(lia) Lay H Tag Order Back Tail) as (Out & All).
split;[change(globals u=globals s);rewrite Out;exact G|exact All].
Qed.
End Qz52b.

Module Qz52c.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz52b.
Theorem empty_table_set_ready {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
root_known_empty s tab -> node_header s tab (n2w 0) idx cap stride -> w2n idx<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> globals t=globals s /\ ready_singleton t tab keys nodes order pos idx size stride cap.
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1) as (str & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(returned_bind_state _ _ _ _ _ _ _ _ R2) as (vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->);clear Run R1 R2.
cbn [extra.OPT_MMAP eval] in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate A].
assert (Fn:FLOOKUP guest_table(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change(code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
pose proof(empty_lookup_returns entry z tab val eq_refl Empty Call) as ->.
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
assert(Mem:memory z=memory s) by exact(f_equal (@memory 64 F) Frame).
assert(Gl:globals z=globals s) by exact(f_equal (@globals 64 F) Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call)) as Dom;change (memaddrs z=memaddrs s) in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (kptr & fin & _ & Branch & ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st) in * end.
assert (T0:has_word st0 (strlit "t") tab) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert (V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Zero:has_word st0 (strlit "leaf") (n2w 0)) by (unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (G:eval st0 zero_leaf_guard=Some(ValWord(n2w 1))) by (cbn [zero_leaf_guard eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) = _ => change (evaluate(Seq (If zero_leaf_guard first_insert_arm panLang.Skip) other,st0)=(Some(panSem.Return ret),fin)) in Branch end.
rewrite evaluate_eqn in Branch;cbn [evaluate_body] in Branch;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Branch;cbn [evaluate_body] in Branch;rewrite G in Branch.
change (negb(bool_decide ((n2w 1:word 64)=n2w 0))) with true in Branch.
destruct (evaluate(first_insert_arm,st0)) as [[r|] finish] eqn:R;[injection Branch as -> ->|exact(False_ind _ (first_insert_exits st0 finish R))].
assert (Head0:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell;change(memaddrs st0) with (memaddrs z);change(memory st0) with (memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:insertion_table_layout st0 tab keys nodes order pos size stride cap) by
(change(insertion_table_layout z tab keys nodes order pos size stride cap);unfold insertion_table_layout,leaf_table_slot,gas_cell;rewrite Dom,Mem;exact Layout).
destruct(first_insert_ready st0 fin tab idx size stride keys nodes order pos cap value ret
(mapped_preserved _ entry _ _ Call M) T0 V0 Head0 Ix Bound Layout0 R) as (Globals & Result).
split;[change(globals fin=globals s);rewrite Globals;exact Gl|exact Result].
Qed.
End Qz52c.

Module Qz52d.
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
Definition skips_count (tab nodes i:word 64) off:=(tab+n2w 24)%w<>node_field_word nodes i(n2w off).
Lemma node_scalar_skips {F} (entry:state 64 F) tab nodes key i off src v:
skips_count tab nodes i off ->has_word entry(strlit "nodes")nodes ->has_word entry key i ->has_word entry src v ->
keeps_count entry tab (panLang.Store(node_field_address key(n2w off))(Var Local src)).
Proof.
intros Diff Nodes Index Value s t Loc Put;split;[exact(eq_trans(proj1(store_keeps_bindings _ _ _ _ Put))Loc)|].
assert(N:has_word s(strlit "nodes")nodes) by(unfold has_word;rewrite Loc;exact Nodes).
assert(K:has_word s key i) by(unfold has_word;rewrite Loc;exact Index).
assert(V:eval s(Var Local src)=Some(ValWord v)) by(cbn [eval];rewrite Loc;exact Value).
destruct(stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ _ N K) V Put) as (_ & _ & Other).
apply Other;exact Diff.
Qed.
Lemma node_copy_skips {F} (entry:state 64 F) tab nodes key i off p:
skips_count tab nodes i off ->has_word entry(strlit "nodes")nodes ->has_word entry key i ->
keeps_count entry tab (panLang.Store(node_field_address key(n2w off))(panLang.Load One p)).
Proof.
intros Diff Nodes Index s t Loc Put;split;[exact(eq_trans(proj1(store_keeps_bindings _ _ _ _ Put))Loc)|].
unfold gas_cell;eapply copy_slot_other;[apply(node_field_eval s key nodes i);unfold has_word;rewrite Loc;assumption|exact Put|exact Diff].
Qed.
Definition skips_repair tab nodes p g sibling:=
skips_count tab nodes sibling 0 /\skips_count tab nodes g 8 /\skips_count tab nodes g 16 /\skips_count tab nodes p 0.
Lemma repair_writes_skip {F} (entry:state 64 F) tab nodes p g sibling:
skips_repair tab nodes p g sibling ->
has_word entry(strlit "nodes")nodes ->has_word entry(strlit "t")tab ->
has_word entry(strlit "p")p ->has_word entry(strlit "g")g ->has_word entry(strlit "s")sibling ->
keeps_count entry tab repair_writes.
Proof.
intros (S & G8 & G16 & P) Nodes T Parent Grand Sibling.
apply keep_seq;[eapply node_scalar_skips;[exact S|exact Nodes|exact Sibling|exact Grand]|].
apply keep_seq;[apply keep_if|].
- eapply keep_header;[frame_offsets|exact T|exact Sibling].
- apply keep_if;eapply node_scalar_skips;[exact G8|exact Nodes|exact Grand|exact Sibling|exact G16|exact Nodes|exact Grand|exact Sibling].
- apply keep_seq;[eapply node_copy_skips;[exact P|exact Nodes|exact Parent]|].
eapply keep_header;[frame_offsets|exact T|exact Parent].
Qed.
End Qz52d.

Module Qz52e.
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
Theorem repair_skips_count {F} (s t:state 64 F) tab nodes leaf p g left right :
skips_repair tab nodes p g (if bool_decide(left=leaf) then right else left) ->
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "leaf") leaf ->
node_link s nodes leaf 0 p -> node_link s nodes p 0 g -> node_link s nodes p 8 left -> node_link s nodes p 16 right ->
evaluate(nonroot_repair,s)=(None,t) -> gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros Safe T B L Mp Mg Ml Mr E.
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
assert (C:keeps_count new tab repair_writes).
{ apply (repair_writes_skip _ _ _ _ _ _ Safe);try (apply bind_other;[discriminate|assumption]);apply bind_same. }
destruct (C _ _ eq_refl R) as [_ Z];unfold gas_cell in *;rewrite <-Mz;exact Z.
- destruct (repair_writes_skip _ _ _ _ _ _ Safe B0 T0 P0 G0 S0 _ _ eq_refl R) as [_ Z].
unfold gas_cell in *;rewrite <-Mz;exact Z.
Qed.
Theorem release_skips_count {F} (s t:state 64 F) tab nodes leaf p g left right test val :
skips_count tab nodes leaf 0 ->skips_repair tab nodes p g (if bool_decide(left=leaf) then right else left) ->
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "leaf") leaf ->
node_link s nodes leaf 0 p -> node_link s nodes p 0 g -> node_link s nodes p 8 left -> node_link s nodes p 16 right ->
eval s root_test=Some(ValWord test) -> negb(bool_decide(test=n2w 0))=false ->
evaluate(delete_links,s)=(Some(panSem.Return val),t) -> gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros Leaf Safe T B L Mp Mg Ml Mr Guard No E.
change (evaluate(Seq (If root_test (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) nonroot_repair) release_leaf,s)=(Some(panSem.Return val),t)) in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E;rewrite Guard in E;cbn [ValWord] in E;rewrite No in E.
destruct (evaluate(nonroot_repair,s)) as [[r|] u] eqn:Rep in E.
{ injection E as -> ->;exact (False_ind _ (falls_through_sound nonroot_repair eq_refl _ _ _ Rep)). }
pose proof (repair_skips_count _ _ _ _ _ _ _ _ _ Safe T B L Mp Mg Ml Mr Rep) as Count.
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite (framed_sound (strlit "t") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact T).
assert (Lu:has_word u (strlit "leaf") leaf) by (unfold has_word;rewrite (framed_sound (strlit "leaf") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact L).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite (framed_sound (strlit "nodes") nonroot_repair eq_refl _ _ _ Rep Logic.I);exact B).
unfold gas_cell;rewrite (release_leaf_memory _ _ _ _ _ _ Tu Lu (node_field_eval u _ _ _ (n2w 0) Bu Lu) E).
- exact Count.
- exact Leaf.
- frame_offsets.
Qed.
End Qz52e.

Module Qz52f.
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
Import Qz52d Qz52e.
Import Qz162 Qz183 Qz15b Qz51c.
Lemma test_current_root {F} (s:state 64 F) tab idx:
has_word s(strlit "t")tab -> has_word s(strlit "leaf")idx ->leaf_table_slot s tab 56 idx ->
eval s root_test=Some(ValWord(n2w 1)).
Proof.
intros T I [D R];change(eval s (Cmp Equal (Var Local(strlit "leaf")) (table_arg 56))=Some(ValWord(n2w 1))).
cbn [eval];rewrite I,(header_read_at s tab 56 idx T D R);cbn [ValWord word_cmp].
assert(Same:bool_decide(idx=idx)=true) by (apply bool_decide_spec;reflexivity);rewrite Same;reflexivity.
Qed.

Theorem release_current_root {F} (s t:state 64 F) tab nodes idx free cap ret:
nodes_separate tab nodes cap ->w2n idx<=cap -> has_word s(strlit "t")tab ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")idx ->
leaf_table_slot s tab 56 idx ->leaf_table_slot s tab 72 free ->
evaluate(delete_links,s)=(Some(panSem.Return ret),t) ->
leaf_table_slot t tab 56 (n2w 0) /\ leaf_table_slot t tab 72 idx /\
node_link t nodes idx 0 free /\
(forall addr, addr<>(tab+n2w 56)%w -> addr<>(tab+n2w 72)%w ->addr<>node_field_word nodes idx(n2w 0) ->
memory t addr=memory s addr).
Proof.
intros Sep Ix T B I Root Free Run.
pose proof(test_current_root s tab idx T I Root) as Test.
change (evaluate(Seq (If root_test (panLang.Store (increment (strlit "t") (n2w 56)) (panLang.Const(n2w 0))) nonroot_repair) release_leaf,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Run;cbn [evaluate_body] in Run;rewrite Test in Run.
cbn [ValWord] in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(evaluate(panLang.Store (increment(strlit "t")(n2w 56))(panLang.Const(n2w 0)),s)) as [[r|] u] eqn:Clear in Run.
{ injection Run as -> ->;exfalso;exact(falls_through_sound (panLang.Store (increment(strlit "t")(n2w 56))(panLang.Const(n2w 0))) eq_refl _ _ _ Clear). }
destruct(stored_word s u _ (panLang.Const(n2w 0)) _ (n2w 0) (increment_eval s _ _ (n2w 56) T) eq_refl Clear) as (_ & RootU & OtherU).
destruct(return_after_store _ _ _ _ _ _ Run) as (v & Chain & Tail).
pose proof(proj1(store_keeps_bindings _ _ _ _ Clear)) as Lu.
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Lu;exact T).
assert(Bu:has_word u(strlit "nodes")nodes) by(unfold has_word;rewrite Lu;exact B).
assert(Iu:has_word u(strlit "leaf")idx) by(unfold has_word;rewrite Lu;exact I).
assert(Du:memaddrs u=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Clear)).
assert(Fu:eval u (table_arg 72)=Some(ValWord free)).
{ apply(header_read_at u tab 72 free Tu);[rewrite Du;exact(proj1 Free)|unfold gas_cell;rewrite OtherU;[exact(proj2 Free)|frame_offsets]]. }
destruct(stored_word _ _ _ _ _ _ (node_field_eval u _ _ _ (n2w 0) Bu Iu) Fu Chain) as (_ & Link & OtherV).
pose proof(proj1(store_keeps_bindings _ _ _ _ Chain)) as Lv.
assert(Tv:has_word v(strlit "t")tab) by(unfold has_word;rewrite Lv;exact Tu).
assert(Iv:has_word v(strlit "leaf")idx) by(unfold has_word;rewrite Lv;exact Iu).
destruct(return_after_store _ _ _ _ _ _ Tail) as (z & Head & End).
destruct(stored_word v z _ (Var Local(strlit "leaf")) _ _ (increment_eval v _ _ (n2w 72) Tv) Iv Head) as (_ & New & OtherZ).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;destruct(_<=?_) in End;[injection End as _ <-|discriminate End].
assert(Dom:memaddrs z=memaddrs u) by (rewrite(proj1(evaluate_invariants _ _ _ _ Head)),(proj1(evaluate_invariants _ _ _ _ Chain));reflexivity).
assert(F56:(tab+n2w 56)%w<>node_field_word nodes idx(n2w 0)) by exact(header_outside_nodes tab nodes cap idx (n2w 0) 56 Sep Ix ltac:(reflexivity) ltac:(reflexivity)).
assert(F72:(tab+n2w 72)%w<>node_field_word nodes idx(n2w 0)) by exact(header_outside_nodes tab nodes cap idx (n2w 0) 72 Sep Ix ltac:(reflexivity) ltac:(reflexivity)).
split;[split;[change(memaddrs z (tab+n2w 56)%w);rewrite Dom,Du;exact(proj1 Root)|change(memory z (tab+n2w 56)%w=panSem.Word(n2w 0));rewrite OtherZ,OtherV;[exact RootU|exact F56|frame_offsets]]|].
split;[split;[change(memaddrs z (tab+n2w 72)%w);rewrite Dom,Du;exact(proj1 Free)|exact New]|].
split;[change(memory z (node_field_word nodes idx(n2w 0))=panSem.Word free);rewrite OtherZ by congruence;exact Link|].
intros addr A B' C;change(memory z addr=memory s addr);rewrite OtherZ,OtherV,OtherU by assumption;reflexivity.
Qed.
End Qz52f.

Module Qz530.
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
Import Qz52d Qz52e.
Import Qz162 Qz183 Qz15b Qz51c.
Import Qz52f.
Lemma last_position_skips_shuffle {F} (s:state 64 F) pos :
has_word s(strlit "pos")pos ->has_word s(strlit "count")pos ->
evaluate(count_shuffle,s)=(None,s).
Proof.
intros P C;rewrite evaluate_eqn;cbn [count_shuffle count_stage site function_body guestFn_htab_del panLang.body evaluate_body eval].
rewrite P,C;cbn [ValWord word_cmp].
assert(Same:bool_decide(pos=pos)=true) by (apply bool_decide_spec;reflexivity);rewrite Same.
change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity.
Qed.
Theorem remove_last_root {F} (s t:state 64 F) tab nodes idx free cap ret :
nodes_separate tab nodes cap -> w2n idx<=cap ->has_word s(strlit "t")tab ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")idx ->has_word s(strlit "pos")(n2w 0) ->
leaf_table_slot s tab 24 (n2w 1) ->leaf_table_slot s tab 56 idx ->leaf_table_slot s tab 72 free ->
evaluate(count_stage,s)=(Some(panSem.Return ret),t) ->
leaf_table_slot t tab 24 (n2w 0) /\ leaf_table_slot t tab 56 (n2w 0) /\
leaf_table_slot t tab 72 idx /\ node_link t nodes idx 0 free /\
(forall a,a<>(tab+n2w 24)%w ->a<>(tab+n2w 56)%w ->a<>(tab+n2w 72)%w -> a<>node_field_word nodes idx(n2w 0) -> memory t a=memory s a).
Proof.
intros Sep Ix T B I P Count Root Free Run.
pose proof (header_read_at s tab 24 (n2w 1) T (proj1 Count) (proj2 Count)) as Read.
rewrite count_site_shape in Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & last & V & Rest & ->).
cbn [count_rhs eval extra.OPT_MMAP] in V;rewrite Read in V;change (Some(ValWord(n2w 0))=Some v) in V;injection V as <-.
set(start:=set_var(strlit "count")(ValWord(n2w 0))s) in *.
assert(C:has_word start(strlit "count")(n2w 0)) by apply bind_same.
assert(Ts:has_word start(strlit "t")tab) by (apply bind_other;[discriminate|exact T]).
rewrite evaluate_eqn in Rest;cbn [evaluate_body] in Rest;rewrite fix_clock_evaluate in Rest.
rewrite(last_position_skips_shuffle start (n2w 0) ltac:(apply bind_other;[discriminate|exact P]) C) in Rest.
destruct(return_after_store _ _ _ _ _ _ Rest) as (u & Put & Repair).
destruct(stored_word start u _ (Var Local(strlit "count")) _ _ (increment_eval _ _ _ (n2w 24) Ts) C Put) as (_ & New & Frame).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as L.
pose proof(proj1(evaluate_invariants _ _ _ _ Put)) as D.
assert(R:leaf_table_slot u tab 56 idx) by (split;[rewrite D;exact(proj1 Root)|unfold gas_cell;rewrite Frame by frame_offsets;exact(proj2 Root)]).
assert(F0:leaf_table_slot u tab 72 free) by (split;[rewrite D;exact(proj1 Free)|unfold gas_cell;rewrite Frame by frame_offsets;exact(proj2 Free)]).
destruct(release_current_root u last tab nodes idx free cap ret Sep Ix ltac:(unfold has_word;rewrite L;exact Ts)
ltac:(unfold has_word;rewrite L;apply bind_other;[discriminate|exact B])
ltac:(unfold has_word;rewrite L;apply bind_other;[discriminate|exact I]) R F0 Repair)
as (Zero & Head & Link & Other).
split;[split;[change(memaddrs last (tab+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Repair)),D;exact(proj1 Count)|]|split;[exact Zero|split;[exact Head|split;[exact Link|]]]].
- change(memory last (tab+n2w 24)%w=panSem.Word(n2w 0));rewrite Other;[exact New|frame_offsets|frame_offsets|exact(count_outside_nodes tab nodes cap idx (n2w 0) Sep Ix ltac:(reflexivity))].
- intros a A B' C' N;change(memory last a=memory s a);rewrite Other,Frame by assumption;reflexivity.
Qed.
End Qz530.

Module Qz531.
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
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Lemma leaf_break_binding {F} (s t:state 64 F) key :
key<>strlit "b" -> evaluate(leaf_body,s)=(Some panSem.Break,t) ->
FLOOKUP(locals t) key=FLOOKUP(locals s) key.
Proof.
intros Diff E.
let p:=eval cbv [leaf_body function_body guestFn_htab_find_leaf panLang.body] in leaf_body in change leaf_body with p in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?e]=>destruct(eval s e) as [v|] end;try discriminate E.
destruct (bool_decide _) in E;try discriminate E.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st) in *;destruct(evaluate(Seq p q,inner)) as [r u] eqn:R in E end.
injection E as -> <-;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in R;cbn [evaluate_body] in R.
lazymatch type of R with context[eval inner ?g]=>destruct(eval inner g) as [[[w]| | ]|] in R end;try discriminate R.
destruct(negb _) in R.
- rewrite (evaluate_eqn panLang.Break) in R;injection R as <-.
change (FLOOKUP (res_var (locals inner) (strlit "b",FLOOKUP (locals s) (strlit "b"))) key=FLOOKUP (locals s) key).
rewrite FLOOKUP_pan_res_var_thm;unfold inner;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite (evaluate_eqn panLang.Skip) in R;cbn [evaluate_body] in R.
exfalso;lazymatch type of R with evaluate(?q,_)=_=>exact(falls_through_sound q eq_refl _ _ _ R) end.
Qed.

Lemma leaf_walk_live {F} (s t:state 64 F) nodes bits live tag i :
ordered_nodes s nodes bits live tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "keybits") bits -> has_word s (strlit "n") i -> live i ->
evaluate(leaf_loop,s)=(None,t) -> exists leaf,has_word t (strlit "n") leaf /\ live leaf.
Proof.
remember(clock s) as fuel;revert s i Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s i -> O B K I Live Run.
change leaf_loop with (While (cursor_guard(strlit "n")) leaf_body) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s (cursor_guard(strlit "n"))) as [[[w]| | ]|] in Run;try discriminate Run.
destruct(negb _) in Run;[|injection Run as <-;exists i;auto].
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s)) as [res u] eqn:E in Run.
assert (Repeat:repeats_loop res=true -> exists child,live child /\ has_word u (strlit "n") child /\
ordered_nodes u nodes bits live tag /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "keybits") bits).
{ intro Rep;destruct(O _ Live) as (Tag & _ & Edges).
destruct(decide(tag i=bits)) as [Eq|Ne].
- destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) i i res B I K Tag ltac:(contradiction) E Rep) as (Diff & _);contradiction.
- destruct(Edges Ne) as (l & h & L & H & VL & VH & _).
destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) l h res B I K Tag ltac:(auto) E Rep) as (_ & [->| ->]).
all:lazymatch goal with |-context[set_var _ (ValWord ?child) _]=>exists child end;
split;[assumption|split;[apply bind_same|split;[exact O|split;apply bind_other;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s) by (pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as [r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl) as (child & Valid & J & O' & B' & K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as <-;exists i;split;[unfold has_word;rewrite(leaf_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|exact Live].
Qed.

Import Qz153 Qz187 Qz161 Qz8c Qz49 Qz183.
Theorem lookup_live_result {F} (s t:state 64 F) tab bytes nodes root live tag ret :
has_word s (strlit "t") tab -> leaf_table_slot s tab 0 bytes -> leaf_table_slot s tab 40 nodes ->
leaf_table_slot s tab 56 root -> ordered_nodes s nodes (bytes*n2w 8)%w live tag -> live root ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\ live i.
Proof.
intros T [D0 H0] [D40 H40] [D56 H56] O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (bits & last & Read & Body & ->).
change(eval s read_key_bits=Some bits) in Read;unfold read_key_bits in Read;cbn [eval extra.OPT_MMAP] in Read;
rewrite (header_read_at s tab 0 bytes T D0 H0) in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits) in Read;injection Read as <-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w) s) in *.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (ptr & mid & Read & Tail & ->).
change(eval one (table_arg 40)=Some ptr) in Read;rewrite (header_read_at one tab 40 nodes ltac:(apply bind_other;[discriminate|exact T]) D40 H40) in Read;injection Read as <-.
set(two:=set_var(strlit "nodes")(ValWord nodes) one) in *.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (i & fin & Read & Run & ->).
change(eval two (table_arg 56)=Some i) in Read;rewrite (header_read_at two tab 56 root ltac:(repeat(apply bind_other;[discriminate|]);exact T) D56 H56) in Read;injection Read as <-.
set(entry:=set_var(strlit "n")(ValWord root) two) in *.
destruct(seq_return_after leaf_loop (panLang.Return(Var Local(strlit "n"))) entry fin ret
ltac:(intros a b w R;exact(proj2(walk_preserves_sound (strlit "t") leaf_loop eq_refl a b _ R))) Run) as (u & Loop & End).
destruct(leaf_walk_live entry u nodes (bytes*n2w 8)%w live tag root O
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
(bind_same _ _ _) Live Loop) as (leaf & L & Valid).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End;destruct(_<=?_) in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
End Qz531.

Module Qz532.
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
Import Qz52d Qz52e.
Import Qz162 Qz183 Qz15b Qz51c.
Import Qz52f.
Import Qz530 Qz531 Qz15a Qz50.
Lemma passed_delete_guard {F} g p (s t:state 64 F):
evaluate(Seq(If g (panLang.Return(panLang.Const(n2w 0))) panLang.Skip)p,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
evaluate(p,s)=(Some(panSem.Return(ValWord(n2w 1))),t).
Proof.
intro E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;
cbn [evaluate_body] in E;destruct (eval s g) as [[[v]| | ]|];try discriminate E;destruct(negb _) in E.
- rewrite(evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E;destruct(_<=?_) in E;discriminate E.
- rewrite(evaluate_eqn panLang.Skip) in E;exact E.
Qed.

Theorem singleton_deletion_site {F} (s t:state 64 F) tab nodes root bytes pos:
code s=guest_table ->has_word s(strlit "t")tab ->leaf_table_slot s tab 0 bytes ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
ordered_nodes s nodes (bytes*n2w 8)%w (fun i=>i=root) (fun _=>(bytes*n2w 8)%w) ->
node_link s nodes root 16 pos ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists (entry fin:state 64 F),state_frame entry=state_frame s /\ state_frame fin=state_frame t /\
has_word entry(strlit "t")tab /\has_word entry(strlit "leaf")root /\has_word entry(strlit "nodes")nodes /\
has_word entry(strlit "pos")pos /\evaluate(count_stage,entry)=(Some(panSem.Return(ValWord(n2w 1))),fin).
Proof.
intros Code T Len Ns Root Tree Pos Run.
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
destruct(lookup_live_result findst z tab bytes nodes root (fun i=>i=root) (fun _=>(bytes*n2w 8)%w) val eq_refl Len Ns Root Tree eq_refl Call) as (i & -> & ->).
pose proof(leaf_preserves_frame findst z _ Code Call) as F1.
apply passed_delete_guard in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (keys & last3 & _ & K & ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st) in * end.
assert(Tk:has_word keyed(strlit "t")tab) by (unfold keyed,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:has_word keyed(strlit "leaf")root) by (unfold keyed,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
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
assert(Ic:has_word compared(strlit "leaf")root) by (apply bind_other;[discriminate|exact Ik]).
destruct(returned_decl _ _ _ _ _ _ _ Body) as (ptr & last & Read & More & ->).
change(eval compared (table_arg 40)=Some ptr) in Read.
assert(Ptr:leaf_table_slot compared tab 40 nodes) by (unfold leaf_table_slot,gas_cell;rewrite Mem,Dom;exact Ns).
rewrite(header_read_at _ _ _ _ Tc (proj1 Ptr) (proj2 Ptr)) in Read;injection Read as <-.
set(pre:=set_var(strlit "nodes")(ValWord nodes)compared) in *.
destruct(returned_decl _ _ _ _ _ _ _ More) as (p & fin & ReadPosition & Final & ->).
assert(Ip:has_word pre(strlit "leaf")root) by (apply bind_other;[discriminate|exact Ic]).
assert(P:node_link pre nodes root 16 pos) by (unfold node_link;change(memory pre) with (memory compared);rewrite Mem;exact Pos).
destruct p as [[w]| | ];[| |];pose proof(loaded_link pre (strlit "leaf") nodes root 16 pos _ (bind_same _ _ _) Ip P ReadPosition) as Eq;try discriminate Eq.
injection Eq as ->.
exists(set_var(strlit "pos")(ValWord pos)pre),fin;split;[exact Fr|split;[reflexivity|]].
split;[apply bind_other;[discriminate|apply bind_other;[discriminate|exact Tc]]|split;[apply bind_other;[discriminate|exact Ip]|split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|exact Final]]]].
Qed.
End Qz532.

Module Qz533.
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
Import Qz52d Qz52e.
Import Qz162 Qz183 Qz15b Qz51c.
Import Qz52f.
Import Qz530 Qz531 Qz15a Qz50.
Import Qz532.
Theorem public_singleton_removed {F} (s t:state 64 F) tab nodes root bytes free cap:
code s=guest_table ->has_word s(strlit "t")tab ->nodes_separate tab nodes cap ->w2n root<=cap ->
leaf_table_slot s tab 0 bytes ->leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
leaf_table_slot s tab 24 (n2w 1) ->leaf_table_slot s tab 72 free ->
ordered_nodes s nodes (bytes*n2w 8)%w (fun i=>i=root) (fun _=>(bytes*n2w 8)%w) ->
node_link s nodes root 16 (n2w 0) ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
leaf_table_slot t tab 24 (n2w 0) /\leaf_table_slot t tab 56 (n2w 0) /\leaf_table_slot t tab 72 root /\
node_link t nodes root 0 free /\
(forall a,a<>(tab+n2w 24)%w ->a<>(tab+n2w 56)%w ->a<>(tab+n2w 72)%w ->a<>node_field_word nodes root(n2w 0) ->memory t a=memory s a).
Proof.
intros Code T Sep Ix Len Ns Root Count Free O Pos Run.
destruct(singleton_deletion_site s t tab nodes root bytes (n2w 0) Code T Len Ns Root O Pos Run)
as (entry & fin & FE & FT & Te & Le & Ne & Pe & Stage).
pose proof(f_equal (@memory 64 F) FE:memory entry=memory s) as ME.
pose proof(f_equal (@memaddrs 64 F) FE:memaddrs entry=memaddrs s) as DE.
pose proof(f_equal (@memory 64 F) FT:memory fin=memory t) as MT.
pose proof(f_equal (@memaddrs 64 F) FT:memaddrs fin=memaddrs t) as DT.
assert(At:forall off w,leaf_table_slot s tab off w -> leaf_table_slot entry tab off w)
by(unfold leaf_table_slot,gas_cell;intros;rewrite ME,DE;assumption).
pose proof(remove_last_root entry fin tab nodes root free cap _ Sep Ix Te Ne Le Pe
(At _ _ Count) (At _ _ Root) (At _ _ Free) Stage) as Removed.
unfold leaf_table_slot,node_link,gas_cell in *;rewrite MT,DT,ME in Removed;exact Removed.
Qed.
End Qz533.

Module Qz534.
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
Import Qz52d Qz52e.
Import Qz162 Qz183 Qz15b Qz51c.
Import Qz52f.
Import Qz15c Qz530.
Definition order_index_expr key:exp 64:=Op Add [Var Local(strlit "order");Panop Mul [Var Local key;panLang.Const(n2w 8)]].
Lemma order_index_eval {F} (s:state 64 F) order key i:
has_word s(strlit "order")order ->has_word s key i ->
eval s(order_index_expr key)=Some(ValWord(order_slot order i)).
Proof.
intros O I;cbn [order_index_expr eval extra.OPT_MMAP];rewrite O,I;
change(Some(ValWord(order+((i*n2w 8)+n2w 0))%w)=Some(ValWord(order_slot order i)));rewrite (proj1 WORD_ADD_0);reflexivity.
Qed.
Definition shuffle_updates:=match count_shuffle with If _ (Dec _ _ _ (Dec _ _ _ p)) _=>p|_=>panLang.Skip end.
Definition shuffle_moved:=Dec (strlit "moved") One (panLang.Load One (order_index_expr (strlit "count"))) shuffle_updates.
Definition shuffle_arm:=Dec (strlit "order") One (table_arg 48) shuffle_moved.
Lemma shuffle_shape:count_shuffle=If (Cmp NotEqual (Var Local(strlit "pos"))(Var Local(strlit "count"))) shuffle_arm panLang.Skip.
Proof. reflexivity. Qed.

Lemma shuffle_table_words {F} (s t:state 64 F) tab nodes order pos last moved:
has_word s(strlit "t")tab -> has_word s(strlit "nodes")nodes -> has_word s(strlit "pos")pos ->
has_word s(strlit "count")last ->leaf_table_slot s tab 48 order ->
memory s(order_slot order last)=panSem.Word moved ->
evaluate(count_shuffle,s)=(None,t) ->
forall addr,(addr<>order_slot order pos ->addr<>node_field_word nodes moved(n2w 16) ->memory t addr=memory s addr) /\
(memory t addr=memory s addr \/memory t addr=panSem.Word pos \/memory t addr=panSem.Word moved).
Proof.
intros T B P C [D Ord] Old Run cell.
destruct(decide(pos=last)) as [->|Ne].
{ rewrite(last_position_skips_shuffle s last P C) in Run;injection Run as <-;auto. }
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
split;[intros A B';change(memory out cell=memory s cell);rewrite Frame,Rest by assumption;reflexivity|].
change(memory out cell=memory s cell \/memory out cell=Word pos \/memory out cell=Word moved).
destruct(decide(cell=node_field_word nodes moved(n2w 16))) as [->|Other];[auto|rewrite Frame by exact Other].
destruct(decide(cell=order_slot order pos)) as [->|Diff];[auto|rewrite Rest by exact Diff;left;reflexivity].
Qed.
End Qz534.

Module Qz535.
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
Import Qz52d Qz52e.
Definition node_word {F} (s:state 64 F) nodes i off:word 64:=
match memory s(node_field_word nodes i(n2w off)) with Word w=>w end.
Lemma node_word_link {F} (s:state 64 F) nodes i off:
node_link s nodes i off (node_word s nodes i off).
Proof. unfold node_link,node_word;destruct(memory s _);reflexivity. Qed.
Definition check_skips (tab nodes i:word 64) off:=bool_decide((tab+n2w 24)%w<>node_field_word nodes i(n2w off)).
Definition check_repair {F} (s:state 64 F) tab nodes leaf (test:word 64):bool:=
check_skips tab nodes leaf 0 &&
(negb(bool_decide(test=n2w 0)) ||
let p:=node_word s nodes leaf 0 in let g:=node_word s nodes p 0 in
let l:=node_word s nodes p 8 in let sib:=if bool_decide(l=leaf) then node_word s nodes p 16 else l in
check_skips tab nodes sib 0 && check_skips tab nodes g 8 && check_skips tab nodes g 16 && check_skips tab nodes p 0).
Lemma check_repair_sound {F} (s t:state 64 F) tab nodes leaf test v:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->
eval s root_test=Some(ValWord test) ->check_repair s tab nodes leaf test=true ->
evaluate(delete_links,s)=(Some(panSem.Return v),t) ->gas_cell t tab 24=gas_cell s tab 24.
Proof.
intros T B L G Safe Run;unfold check_repair in Safe;apply Bool.andb_true_iff in Safe as [Leaf Other].
unfold check_skips in Leaf;apply bool_decide_spec in Leaf.
destruct(negb(bool_decide(test=n2w 0))) eqn:D.
- exact(root_repair_count s t tab leaf _ test v T L (node_field_eval s _ _ _ (n2w 0) B L) Leaf G D Run).
- cbn [orb] in Other.
eapply release_skips_count;[exact Leaf| |exact T|exact B|exact L|apply node_word_link|apply node_word_link|apply node_word_link|apply node_word_link|exact G|exact D|exact Run].
repeat rewrite Bool.andb_true_iff in Other;unfold check_skips in Other;repeat rewrite bool_decide_spec in Other.
unfold skips_repair;tauto.
Qed.
End Qz535.

Module Qz536.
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
Import Qz535 Qz52d.
Lemma bounded_skip_check tab nodes cap i off:nodes_separate tab nodes cap ->w2n i<=cap ->off<32 ->
check_skips tab nodes i off=true.
Proof.
intros Sep I O;apply bool_decide_spec;apply(count_outside_nodes tab nodes cap);[exact Sep|exact I|].
rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia].
Qed.
Theorem bounded_links_check {F} (s:state 64 F) tab nodes leaf test cap:
nodes_separate tab nodes cap ->w2n leaf<=cap ->
(test=n2w 0 ->let p:=node_word s nodes leaf 0 in let g:=node_word s nodes p 0 in
let l:=node_word s nodes p 8 in let sib:=if bool_decide(l=leaf) then node_word s nodes p 16 else l in
w2n p<=cap /\w2n g<=cap /\w2n sib<=cap) ->check_repair s tab nodes leaf test=true.
Proof.
intros Sep Leaf Bounds;unfold check_repair;apply Bool.andb_true_iff;split;[apply(bounded_skip_check _ _ cap);[exact Sep|exact Leaf|lia]|].
destruct(bool_decide(test=n2w 0)) eqn:E;[apply bool_decide_spec in E|reflexivity].
cbn [negb orb];destruct(Bounds E) as (P & G & S).
repeat rewrite Bool.andb_true_iff;repeat split;apply(bounded_skip_check _ _ cap);assumption || lia.
Qed.
End Qz536.

Module Qz537.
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
Import Qz535.
Definition repair_choice:=match delete_links with Seq p _=>p|_=>panLang.Skip end.
Lemma successful_repair_inputs {F} (s t:state 64 F) v:evaluate(delete_links,s)=(Some(panSem.Return v),t) ->
exists nodes leaf test,has_word s(strlit "nodes")nodes /\has_word s(strlit "leaf")leaf /\eval s root_test=Some(ValWord test).
Proof.
intros Run;change(evaluate(Seq repair_choice release_leaf,s)=(Some(panSem.Return v),t)) in Run.
rewrite(evaluate_eqn(Seq _ _)) in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(repair_choice,s)) as [[out|] u] eqn:C in Run.
{ injection Run as -> <-;exfalso;exact(falls_through_sound repair_choice eq_refl _ _ _ C). }
assert(G:exists w,eval s root_test=Some(ValWord w)).
{ change(evaluate(If root_test (panLang.Store(increment(strlit "t")(n2w 56))(panLang.Const(n2w 0)))nonroot_repair,s)=(None,u)) in C.
rewrite(evaluate_eqn(If _ _ _)) in C;cbn [evaluate_body] in C.
destruct(eval s root_test) as [[[w]| | ]|] eqn:G;try discriminate C;exists w;reflexivity. }
destruct G as [test G];destruct(return_after_store _ _ _ _ _ _ Run) as (x & Store & _).
assert(Inputs:exists nodes leaf,has_word u(strlit "nodes")nodes /\has_word u(strlit "leaf")leaf).
{ change(evaluate(panLang.Store(node_field_address (strlit "leaf")(n2w 0))(table_arg 72),u)=(None,x)) in Store.
rewrite evaluate_eqn in Store;cbn [evaluate_body node_field_address eval extra.OPT_MMAP] in Store.
destruct(FLOOKUP(locals u)(strlit "nodes")) as [[[nodes]| | ]|] eqn:N;
destruct(FLOOKUP(locals u)(strlit "leaf")) as [[[leaf]| | ]|] eqn:L;try discriminate Store.
exists nodes,leaf;auto. }
destruct Inputs as (nodes & leaf & N & L);exists nodes,leaf,test;split;[|split;[|exact G]];
unfold has_word in *;[rewrite <-(framed_sound(strlit "nodes") repair_choice eq_refl s u None C I)|rewrite <-(framed_sound(strlit "leaf") repair_choice eq_refl s u None C I)];assumption.
Qed.
End Qz537.

Module Qz538.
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
Import Qz52d Qz52e.
Import Qz162 Qz183 Qz15b Qz51c.
Import Qz52f.
Import Qz15c Qz530.
Import Qz4b Qz534 Qz536 Qz535.
Lemma order_slot_unsigned (order pos:word 64) cap:
w2n order+(cap+1)*8<=w2n heap_limit ->w2n pos<=cap ->
w2n(order_slot order pos)=w2n order+w2n pos*8.
Proof.
intros Room Ix;change(w2n order+(cap+1)*8<=2952790016) in Room.
unfold order_slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 8:word 64)) with 8;
change(dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
Lemma compacted_node_separate tab nodes order cap i moved pos off:
array_ranges tab nodes order cap ->w2n i<=cap ->w2n moved<=cap ->w2n pos<=cap ->off<32 ->
node_field_word nodes i(n2w off)<>order_slot order pos /\
(off<>16 ->node_field_word nodes i(n2w off)<>node_field_word nodes moved(n2w 16)).
Proof.
intros (Lo & NR & OR) Ix M P O.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
assert(Of:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64) with 18446744073709551616;lia]).
assert(A:w2n(node_field_word nodes i(n2w off))=w2n nodes+w2n i*32+off) by(rewrite(bounded_node_field nodes i(n2w off) cap Fit Ix ltac:(lia)),Of;reflexivity).
split.
- intro Eq;apply(f_equal w2n) in Eq;rewrite A,(order_slot_unsigned order pos cap OR P) in Eq;lia.
- intros Ne Eq;apply(f_equal w2n) in Eq;rewrite A,(bounded_node_field nodes moved(n2w 16) cap Fit M ltac:(reflexivity)) in Eq.
change(w2n(n2w 16:word 64)) with 16 in Eq;destruct(N.lt_trichotomy (w2n i) (w2n moved)) as [Less|[Same|More]];lia.
Qed.
Definition selected_links_fit {F} (s:state 64 F) nodes leaf cap :=
let p:=node_word s nodes leaf 0 in let g:=node_word s nodes p 0 in let l:=node_word s nodes p 8 in
let sib:=if bool_decide(l=leaf) then node_word s nodes p 16 else l in
w2n p<=cap /\ w2n g<=cap /\ w2n sib<=cap.
Theorem compacted_links_fit {F} (s t:state 64 F) tab nodes order pos last moved leaf cap:
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n leaf<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "pos")pos ->has_word s(strlit "count")last ->
leaf_table_slot s tab 48 order ->memory s(order_slot order last)=panSem.Word moved ->
selected_links_fit s nodes leaf cap -> evaluate(count_shuffle,s)=(None,t) ->
selected_links_fit t nodes leaf cap.
Proof.
intros R P M I T B L C Ord Last Old Run.
pose proof(shuffle_table_words s t tab nodes order pos last moved T B L C Ord Last Run) as Changed.
assert(Same:forall i off,w2n i<=cap ->off<32 ->off<>16 ->node_word t nodes i off=node_word s nodes i off).
{ intros i off Ix Small Ne;destruct(compacted_node_separate _ _ _ _ _ _ _ _ R Ix M P Small) as (A & D).
unfold node_word;rewrite(proj1(Changed _) A (D Ne));reflexivity. }
unfold selected_links_fit in *;cbv zeta in *.
rewrite(Same leaf 0 I ltac:(reflexivity) ltac:(discriminate)).
set(p:=node_word s nodes leaf 0) in *;destruct Old as (Parent & Grand & Sibling).
rewrite(Same p 0 Parent ltac:(reflexivity) ltac:(discriminate)),(Same p 8 Parent ltac:(reflexivity) ltac:(discriminate)).
split;[exact Parent|split;[exact Grand|]].
destruct(bool_decide(node_word s nodes p 8=leaf));[|exact Sibling].
destruct(proj2(Changed(node_field_word nodes p(n2w 16)))) as [Eq|[Eq|Eq]];unfold node_word in *;rewrite Eq;assumption.
Qed.
End Qz538.

Module Qz539.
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




Fixpoint bounded_write_block (keys:list mlstring)(p:prog 64):bool:=
match p with Seq a b|If _ a b=>bounded_write_block keys a && bounded_write_block keys b
|panLang.Store _ (Var Local k)=>List.existsb(fun x=>bool_decide(k=x))keys
|panLang.Return _|panLang.Skip=>true|_=>false end.
End Qz539.

Module Qz53a.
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
Import Qz52e.
Import Qz162 Qz183 Qz15b Qz51c.
Import Qz52f.
Import Qz15c Qz530.
Import Qz4b Qz534 Qz536 Qz535.
Import Qz537 Qz538 Qz539 Qz52d.
Theorem multi_entry_count_stage {F} (s t:state 64 F) tab nodes order pos current moved leaf root cap ret:
array_ranges tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n leaf<=cap ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "leaf")leaf ->has_word s(strlit "pos")pos ->
leaf_table_slot s tab 48 order ->leaf_table_slot s tab 56 root ->leaf_table_slot s tab 24 current ->
memory s(order_slot order (current-n2w 1)%w)=panSem.Word moved ->
(leaf<>root ->selected_links_fit s nodes leaf cap) ->
evaluate(count_stage,s)=(Some(panSem.Return ret),t) ->
leaf_table_slot t tab 24 (current-n2w 1)%w.
Proof.
intros R P M I T B L Pos Ord Root Count Last Bounds Run.
pose proof R as (Lo & NR & OR).
assert(Sep:nodes_separate tab nodes cap) by (unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
pose proof(header_read_at s tab 24 current T (proj1 Count) (proj2 Count)) as Read.
rewrite count_site_shape in Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & fin & V & Rest & ->).
cbn [count_rhs eval extra.OPT_MMAP] in V;rewrite Read in V;injection V as <-.
set(last:=(current-n2w 1)%w) in *;set(start:=set_var(strlit "count")(ValWord last)s) in *.
assert(Ts:has_word start(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Bs:has_word start(strlit "nodes")nodes) by(apply bind_other;[discriminate|exact B]).
assert(Ps:has_word start(strlit "pos")pos) by(apply bind_other;[discriminate|exact Pos]).
assert(Cs:has_word start(strlit "count")last) by apply bind_same.
rewrite evaluate_eqn in Rest;cbn [evaluate_body] in Rest;rewrite fix_clock_evaluate in Rest.
destruct(evaluate(count_shuffle,start)) as [[r|] u] eqn:Sh in Rest.
{ injection Rest as -> ->;exfalso;exact(falls_through_sound count_shuffle eq_refl _ _ _ Sh). }
assert(Kept:forall k w,has_word start k w -> framed k count_shuffle=true ->has_word u k w).
{ intros k w H Safe;unfold has_word;rewrite(framed_sound k count_shuffle Safe _ _ _ Sh Logic.I);exact H. }
assert(Tu:has_word u(strlit "t")tab) by exact(Kept _ _ Ts eq_refl).
destruct(return_after_store _ _ _ _ _ _ Rest) as (z & Put & Repair).
destruct(stored_word u z _ (Var Local(strlit "count")) _ _ (increment_eval u _ _ (n2w 24) Tu) (Kept _ _ Cs eq_refl) Put) as (_ & Written & Other).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Loc.
assert(Tz:has_word z(strlit "t")tab) by (unfold has_word;rewrite Loc;exact Tu).
assert(Bz:has_word z(strlit "nodes")nodes) by (unfold has_word;rewrite Loc;exact(Kept _ _ Bs eq_refl)).
assert(Lz:has_word z(strlit "leaf")leaf) by (unfold has_word;rewrite Loc;exact(Kept (strlit "leaf") leaf ltac:(apply bind_other;[discriminate|exact L]) eq_refl)).
assert(Dz:memaddrs z=memaddrs s) by(rewrite(proj1(evaluate_invariants _ _ _ _ Put)),(proj1(evaluate_invariants _ _ _ _ Sh));reflexivity).
assert(Rz:leaf_table_slot z tab 56 root).
{ split;[rewrite Dz;exact(proj1 Root)|unfold gas_cell;rewrite Other by frame_offsets].
rewrite(proj1(shuffle_table_words start u tab nodes order pos last moved Ts Bs Ps Cs Ord Last Sh _)).
- exact(proj2 Root).
- intro Eq;apply(f_equal w2n) in Eq;rewrite (order_slot_unsigned order pos cap OR P) in Eq;
unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 56:word 64)) with 56 in Eq;
change(dimword 64) with 18446744073709551616 in *;pose proof(w2n_lt order);rewrite N.mod_small in Eq by lia;lia.
- exact(header_outside_nodes tab nodes cap moved(n2w 16) 56 Sep M ltac:(reflexivity) ltac:(reflexivity)). }
destruct(successful_repair_inputs z fin ret Repair) as (bn & id & test & BB & LL & G).
unfold has_word in BB,LL;rewrite Bz in BB;rewrite Lz in LL;injection BB as <-;injection LL as <-.
assert(Safe:check_repair z tab nodes leaf test=true).
{ apply(bounded_links_check z tab nodes leaf test cap Sep I);intro Zero.
assert(Ne:leaf<>root) by (intros <-;rewrite(test_current_root z tab leaf Tz Lz Rz) in G;rewrite Zero in G;discriminate).
pose proof(compacted_links_fit start u tab nodes order pos last moved leaf cap R P M I Ts Bs Ps Cs Ord Last (Bounds Ne) Sh) as Old.
assert(K:forall i off,w2n i<=cap ->off<32 ->node_word z nodes i off=node_word u nodes i off).
{ intros i off Ix Small;unfold node_word;rewrite Other;[reflexivity|intro Eq;pose proof(bounded_skip_check tab nodes cap i off Sep Ix Small) as H;unfold check_skips in H;apply bool_decide_spec in H;congruence]. }
change(selected_links_fit z nodes leaf cap);unfold selected_links_fit in *;cbv zeta in *.
rewrite(K leaf 0 I ltac:(reflexivity));set(p:=node_word u nodes leaf 0) in *.
destruct Old as (Bound & GBound & SBound);rewrite(K p 0 Bound ltac:(reflexivity)),(K p 8 Bound ltac:(reflexivity)),(K p 16 Bound ltac:(reflexivity));auto. }
split;[change(memaddrs fin (tab+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Repair)),Dz;exact(proj1 Count)|].
change(gas_cell fin tab 24=Word last);rewrite(check_repair_sound z fin tab nodes leaf test ret Tz Bz Lz G Safe Repair);exact Written.
Qed.
End Qz53a.

Module Qz53b.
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
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Import Qz531.
Lemma break_at_leaf_tag {F} (s t:state 64 F) nodes i bits b :
has_word s (strlit "nodes") nodes -> has_word s (strlit "n") i -> has_word s (strlit "keybits") bits ->
valid_field s nodes i 24 b ->evaluate(leaf_body,s)=(Some panSem.Break,t) ->b=bits.
Proof.
intros B I Bits (Val & Dom) E.
pose proof (node_read s nodes i 24 _ b B I Val Dom) as Rb.
unfold leaf_body,function_body,guestFn_htab_find_leaf in E;cbn [panLang.body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Rb;rewrite Rb in E;cbn [shape_of ValWord] in E.
destruct (bool_decide _) in E;[|discriminate E].
set (u:=set_var (strlit "b") (ValWord b) s) in *.
lazymatch type of E with context [evaluate(Seq ?p ?q,?st)]=>destruct (evaluate(Seq p q,st)) as [res z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body eval] in Body.
assert (Bu:has_word u (strlit "b") b) by apply bind_same.
assert (Ku:has_word u (strlit "keybits") bits) by (apply bind_other;[discriminate|exact Bits]).
change (set_locals (locals s |+ (strlit "b",ValWord b)) s) with u in Body;rewrite Bu,Ku in Body;cbn [ValWord word_cmp] in Body;destruct (bool_decide(b=bits)) eqn:Same.
- now apply bool_decide_spec in Same.
- change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite (evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
exfalso;lazymatch type of Body with evaluate(?q,_)=_=>exact(falls_through_sound q eq_refl _ _ _ Body) end.
Qed.
Lemma leaf_walk_terminal {F} (s t:state 64 F) nodes bits live tag i :
ordered_nodes s nodes bits live tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "keybits") bits -> has_word s (strlit "n") i -> live i ->
evaluate(leaf_loop,s)=(None,t) -> exists leaf,has_word t (strlit "n") leaf /\ live leaf /\ (leaf=n2w 0 \/ tag leaf=bits).
Proof.
remember(clock s) as fuel;revert s i Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s i -> O B K I Live Run.
change leaf_loop with (While (cursor_guard(strlit "n")) leaf_body) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
cbn [cursor_guard eval] in Run;rewrite I in Run;cbn [ValWord word_cmp] in Run.
destruct (bool_decide(i=n2w 0)) eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as <-;exists (n2w 0);auto. }
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s)) as [res u] eqn:E in Run.
assert (Repeat:repeats_loop res=true -> exists child,live child /\ has_word u (strlit "n") child /\
ordered_nodes u nodes bits live tag /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "keybits") bits).
{ intro Rep;destruct(O _ Live) as (Tag & _ & Edges).
destruct(decide(tag i=bits)) as [Eq|Ne].
- destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) i i res B I K Tag ltac:(contradiction) E Rep) as (Diff & _);contradiction.
- destruct(Edges Ne) as (l & h & L & H & VL & VH & _).
destruct(leaf_child_step (dec_clock s) u nodes i bits (tag i) l h res B I K Tag ltac:(auto) E Rep) as (_ & [->| ->]).
all:lazymatch goal with |-context[set_var _ (ValWord ?child) _]=>exists child end;
split;[assumption|split;[apply bind_same|split;[exact O|split;apply bind_other;[discriminate|assumption|discriminate|assumption]]]].
}
assert(Step:clock u<clock s) by (pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as [r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl) as (child & Valid & J & O' & B' & K');exact(IH _ Step u child eq_refl O' B' K' J Valid Run)].
injection Run as <-;exists i;split;[unfold has_word;rewrite(leaf_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I|split;[exact Live|right;exact(break_at_leaf_tag (dec_clock s) u nodes i bits (tag i) B I K (proj1(O _ Live)) E)]].
Qed.

Import Qz153 Qz187 Qz161 Qz8c Qz49 Qz183.
Theorem lookup_terminal_result {F} (s t:state 64 F) tab bytes nodes root live tag ret :
has_word s (strlit "t") tab -> leaf_table_slot s tab 0 bytes -> leaf_table_slot s tab 40 nodes ->
leaf_table_slot s tab 56 root -> ordered_nodes s nodes (bytes*n2w 8)%w live tag -> live root ->
evaluate(function_body guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\ live i /\ (i=n2w 0 \/ tag i=(bytes*n2w 8)%w).
Proof.
intros T [D0 H0] [D40 H40] [D56 H56] O Live E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (bits & last & Read & Body & ->).
change(eval s read_key_bits=Some bits) in Read;unfold read_key_bits in Read;cbn [eval extra.OPT_MMAP] in Read;
rewrite (header_read_at s tab 0 bytes T D0 H0) in Read;change(Some(ValWord(bytes*n2w 8)%w)=Some bits) in Read;injection Read as <-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w) s) in *.
destruct(returned_decl _ _ _ _ _ _ _ Body) as (ptr & mid & Read & Tail & ->).
change(eval one (table_arg 40)=Some ptr) in Read;rewrite (header_read_at one tab 40 nodes ltac:(apply bind_other;[discriminate|exact T]) D40 H40) in Read;injection Read as <-.
set(two:=set_var(strlit "nodes")(ValWord nodes) one) in *.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (i & fin & Read & Run & ->).
change(eval two (table_arg 56)=Some i) in Read;rewrite (header_read_at two tab 56 root ltac:(repeat(apply bind_other;[discriminate|]);exact T) D56 H56) in Read;injection Read as <-.
set(entry:=set_var(strlit "n")(ValWord root) two) in *.
destruct(seq_return_after leaf_loop (panLang.Return(Var Local(strlit "n"))) entry fin ret
ltac:(intros a b w R;exact(proj2(walk_preserves_sound (strlit "t") leaf_loop eq_refl a b _ R))) Run) as (u & Loop & End).
destruct(leaf_walk_terminal entry u nodes (bytes*n2w 8)%w live tag root O
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
(bind_same _ _ _) Live Loop) as (leaf & L & Valid & Terminal).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite L in End;destruct(_<=?_) in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
End Qz53b.

Module Qz53c.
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
Import Qz52d Qz52e.
Import Qz162 Qz183 Qz15b Qz51c.
Import Qz52f.
Import Qz530 Qz531 Qz15a Qz50.
Import Qz532 Qz53b Qz535.
Theorem ordered_deletion_site {F} (s t:state 64 F) tab nodes root bytes live tag:
code s=guest_table ->has_word s(strlit "t")tab ->leaf_table_slot s tab 0 bytes ->
leaf_table_slot s tab 40 nodes ->leaf_table_slot s tab 56 root ->
ordered_nodes s nodes (bytes*n2w 8)%w live tag -> live root ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf (entry fin:state 64 F),live leaf /\ leaf<>n2w 0 /\ tag leaf=(bytes*n2w 8)%w /\ state_frame entry=state_frame s /\ state_frame fin=state_frame t /\
has_word entry(strlit "t")tab /\has_word entry(strlit "leaf")leaf /\has_word entry(strlit "nodes")nodes /\
has_word entry(strlit "pos")(node_word s nodes leaf 16) /\evaluate(count_stage,entry)=(Some(panSem.Return(ValWord(n2w 1))),fin).
Proof.
intros Code T Len Ns Root Tree Live Run.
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
destruct(lookup_terminal_result findst z tab bytes nodes root live tag val eq_refl Len Ns Root Tree Live Call) as (i & -> & Valid & Terminal).
pose proof(leaf_preserves_frame findst z _ Code Call) as F1.
assert(Nonzero:i<>n2w 0).
{ intro Zero;subst i.
lazymatch type of Tail with evaluate(_,?st)=_=>set(checked:=st) in Tail end.
assert(ReadZero:has_word checked(strlit "leaf")(n2w 0)) by apply bind_same.
rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Tail.
cbn [evaluate_body eval] in Tail;rewrite ReadZero in Tail;cbn [ValWord word_cmp] in Tail.
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Tail.
rewrite (evaluate_eqn (panLang.Return _)) in Tail;cbn [evaluate_body eval] in Tail;destruct(_<=?_) in Tail;discriminate Tail. }
destruct Terminal as [Z|Terminal];[contradiction|].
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
destruct(returned_decl _ _ _ _ _ _ _ Body) as (ptr & last & Read & More & ->).
change(eval compared (table_arg 40)=Some ptr) in Read.
assert(Ptr:leaf_table_slot compared tab 40 nodes) by (unfold leaf_table_slot,gas_cell;rewrite Mem,Dom;exact Ns).
rewrite(header_read_at _ _ _ _ Tc (proj1 Ptr) (proj2 Ptr)) in Read;injection Read as <-.
set(pre:=set_var(strlit "nodes")(ValWord nodes)compared) in *.
destruct(returned_decl _ _ _ _ _ _ _ More) as (p & fin & ReadPosition & Final & ->).
assert(Ip:has_word pre(strlit "leaf")i) by (apply bind_other;[discriminate|exact Ic]).
set(pos:=node_word s nodes i 16).
assert(P:node_link pre nodes i 16 pos) by (unfold node_link;change(memory pre) with (memory compared);rewrite Mem;apply node_word_link).
destruct p as [[w]| | ];[| |];pose proof(loaded_link pre (strlit "leaf") nodes i 16 pos _ (bind_same _ _ _) Ip P ReadPosition) as Eq;try discriminate Eq.
injection Eq as ->.
exists i,(set_var(strlit "pos")(ValWord pos)pre),fin;split;[exact Valid|split;[exact Nonzero|split;[exact Terminal|]]];split;[exact Fr|split;[reflexivity|]].
split;[apply bind_other;[discriminate|apply bind_other;[discriminate|exact Tc]]|split;[apply bind_other;[discriminate|exact Ip]|split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|exact Final]]]].
Qed.
End Qz53c.

Module Qz53d.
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
Import Qz52e.
Import Qz162 Qz183 Qz15b Qz51c.
Import Qz52f.
Import Qz15c Qz530.
Import Qz4b Qz534 Qz536 Qz535.
Import Qz537 Qz538 Qz539 Qz52d.
Import Qz53a Qz53c Qz15a.
Definition deletion_table_layout {F} (s:state 64 F) tab current:Prop:=
exists nodes order root bytes cap live tag moved,
array_ranges tab nodes order cap /\ leaf_table_slot s tab 0 bytes /\leaf_table_slot s tab 40 nodes /\
leaf_table_slot s tab 48 order /\leaf_table_slot s tab 56 root /\
memory s(order_slot order (current-n2w 1)%w)=panSem.Word moved /\w2n moved<=cap /\
live root /\ordered_nodes s nodes (bytes*n2w 8)%w live tag /\
forall leaf,live leaf ->leaf<>n2w 0 ->tag leaf=(bytes*n2w 8)%w ->
w2n leaf<=cap /\ w2n(node_word s nodes leaf 16)<=cap /\ (leaf<>root ->selected_links_fit s nodes leaf cap).

Lemma deletion_layout_frame {F} (s t:state 64 F) tab current :
memory t=memory s ->memaddrs t=memaddrs s ->deletion_table_layout s tab current ->deletion_table_layout t tab current.
Proof.
intros M D;unfold deletion_table_layout,leaf_table_slot,gas_cell,ordered_nodes,valid_field,node_link,selected_links_fit,node_word;rewrite M,D;auto.
Qed.
Theorem successful_table_count {F} (s t:state 64 F) tab current :
code s=guest_table ->has_word s(strlit "t")tab ->leaf_table_slot s tab 24 current ->
deletion_table_layout s tab current ->
evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
leaf_table_slot t tab 24 (current-n2w 1)%w.
Proof.
intros Code T Count (nodes & order & root & bytes & cap & live & tag & moved & R & Len & Ns & Ord & Root & Last & M & Live & O & Indices) Run.
destruct(ordered_deletion_site s t tab nodes root bytes live tag Code T Len Ns Root O Live Run)
as (leaf & entry & fin & Valid & NZ & Terminal & Fe & Ft & Te & Le & Ne & Pe & Stage).
destruct(Indices leaf Valid NZ Terminal) as (I & P & Links).
pose proof(f_equal (@memory 64 F) Fe:memory entry=memory s) as Mem.
pose proof(f_equal (@memaddrs 64 F) Fe:memaddrs entry=memaddrs s) as Dom.
assert(Slot:forall off value,leaf_table_slot s tab off value ->leaf_table_slot entry tab off value)
by (unfold leaf_table_slot,gas_cell;intros;rewrite Mem,Dom;assumption).
pose proof(multi_entry_count_stage entry fin tab nodes order (node_word s nodes leaf 16) current moved leaf root cap _
R P M I Te Ne Le Pe (Slot _ _ Ord) (Slot _ _ Root) (Slot _ _ Count) ltac:(rewrite Mem;exact Last)
ltac:(unfold selected_links_fit,node_word in *;rewrite Mem;exact Links) Stage) as Result.
unfold leaf_table_slot,gas_cell in Result;
rewrite(f_equal (@memory 64 F) Ft:memory fin=memory t),(f_equal (@memaddrs 64 F) Ft:memaddrs fin=memaddrs t) in Result;exact Result.
Qed.
End Qz53d.

Module Qz53e.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz53d Qz538 Qz535 Qz51f.
Definition rollback_tree {F} (s:state 64 F) nodes root bits cap live tag :=
ordered_nodes s nodes bits live tag /\live root /\(forall i,live i ->w2n i<=cap) /\
forall i,live i ->tag i=bits ->w2n(node_word s nodes i 16)<=cap /\
(i<>root ->let p:=node_word s nodes i 0 in live p /\tag p<>bits /\w2n(node_word s nodes p 0)<=cap).

Lemma rollback_tree_links {F} (s:state 64 F) nodes root bits cap live tag leaf :
rollback_tree s nodes root bits cap live tag ->live leaf ->tag leaf=bits ->leaf<>root ->
selected_links_fit s nodes leaf cap.
Proof.
intros (O & _ & B & Parents) L Leaf Diff;destruct(Parents leaf L Leaf) as (_ & P).
destruct(P Diff) as (V & Internal & Grand).
set(p:=node_word s nodes leaf 0) in *;destruct(O p V) as (_ & _ & Edges).
destruct(Edges Internal) as (l & h & (Left & _) & (Right & _) & VL & VH & _).
unfold selected_links_fit;fold p;split;[exact(B _ V)|split;[exact Grand|]].
unfold node_word,node_link in *;rewrite Left;destruct(bool_decide(l=leaf));[rewrite Right;exact(B _ VH)|exact(B _ VL)].
Qed.

Definition indexed_rollback_table {F} (s:state 64 F) tab nodes order root bytes current cap live tag :=
array_ranges tab nodes order cap /\w2n current<=cap /\
leaf_table_slot s tab 0 bytes /\leaf_table_slot s tab 24 current /\leaf_table_slot s tab 40 nodes /\
leaf_table_slot s tab 48 order /\leaf_table_slot s tab 56 root /\
rollback_tree s nodes root (bytes*n2w 8)%w cap live tag /\
forall j,w2n j<w2n current ->exists i,memory s(order_slot order j)=Word i /\ live i.

Theorem indexed_table_deletion {F} (s:state 64 F) tab nodes order root bytes current cap live tag :
0<w2n current ->indexed_rollback_table s tab nodes order root bytes current cap live tag ->
deletion_table_layout s tab current.
Proof.
intros Pos (R & C & Len & Count & N & Ord & Root & Tree & Index).
pose proof Tree as (O & V & B & Leaf).
destruct(Index (current-n2w 1)%w ltac:(rewrite word_sub_w2n by (apply WORD_LS;change(1<=w2n current);lia);change(w2n current-1<w2n current);lia)) as (moved & Last & Valid).
exists nodes,order,root,bytes,cap,live,tag,moved.
split;[exact R|split;[exact Len|split;[exact N|split;[exact Ord|split;[exact Root|]]]]].
split;[exact Last|split;[exact(B _ Valid)|split;[exact V|split;[exact O|]]]].
intros i Li NZ Tag;split;[exact(B _ Li)|split;[exact(proj1(Leaf _ Li Tag))|apply(rollback_tree_links _ _ _ _ _ _ _ _ Tree Li Tag)]].
Qed.
End Qz53e.

Module Qz53f.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz53d Qz538 Qz535 Qz51f.
Import Qz53e.
Inductive indexed_cell (tab nodes order:word 64) (cap:N):word 64->Prop :=
| indexed_header off: off<88 ->indexed_cell tab nodes order cap (tab+n2w off)%w
| indexed_node i off: w2n i<=cap ->off<32 ->indexed_cell tab nodes order cap (node_field_word nodes i(n2w off))
| indexed_order j: w2n j<=cap ->indexed_cell tab nodes order cap (order_slot order j).

Theorem indexed_table_frame {F} (s t:state 64 F) tab nodes order root bytes current cap live tag:
indexed_rollback_table s tab nodes order root bytes current cap live tag ->
(forall a,indexed_cell tab nodes order cap a ->
memory t a=memory s a /\ (memaddrs s a -> memaddrs t a)) ->
indexed_rollback_table t tab nodes order root bytes current cap live tag.
Proof.
intros (Ranges & Count & Len & C & N & Ord & Top & (Tree & Root & B & Parents) & Index) Frame.
assert(Header:forall off w,off<88 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Small (D & V);destruct(Frame _ (indexed_header _ _ _ _ off Small)) as (E & Dom).
split;[auto|unfold gas_cell in *;rewrite E;exact V]. }
assert(Field:forall i off w,live i ->off<32 ->valid_field s nodes i off w ->valid_field t nodes i off w).
{ intros i off w L Small (V & D);destruct(Frame _ (indexed_node _ _ _ _ i off (B i L) Small)) as (E & Dom).
split;[unfold node_link in *;rewrite E;exact V|auto]. }
assert(Read:forall i off,live i ->off<32 ->node_word t nodes i off=node_word s nodes i off).
{ intros i off L Small;unfold node_word;rewrite(proj1(Frame _ (indexed_node _ _ _ _ i off (B i L) Small)));reflexivity. }
split;[exact Ranges|split;[exact Count|]].
split;[apply Header;[reflexivity|exact Len]|split;[apply Header;[reflexivity|exact C]|]].
split;[apply Header;[reflexivity|exact N]|split;[apply Header;[reflexivity|exact Ord]|]].
split;[apply Header;[reflexivity|exact Top]|split].
- split.
+ intros i L;destruct(Tree i L) as (Tag & Bound & Edges);split;[apply Field;[exact L|reflexivity|exact Tag]|].
split;[exact Bound|intros Diff];destruct(Edges Diff) as (l & h & Left & Right & Rest).
exists l,h;split;[apply Field;[exact L|reflexivity|exact Left]|split;[apply Field;[exact L|reflexivity|exact Right]|exact Rest]].
+ split;[exact Root|split;[exact B|]];intros i L Leaf;destruct(Parents _ L Leaf) as (Pos & Parent).
rewrite(Read i 16 L eq_refl),(Read i 0 L eq_refl);split;[exact Pos|intros Diff].
destruct(Parent Diff) as (P & Internal & Grand);cbv zeta;rewrite(Read _ 0 P eq_refl);auto.
- intros j Small;destruct(Index j Small) as (i & E & L);exists i;split;[|exact L].
rewrite(proj1(Frame _ (indexed_order _ _ _ _ j (N.le_trans _ _ _ (N.lt_le_incl _ _ Small) Count))));exact E.
Qed.
End Qz53f.

Module Qz540.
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
Import Qz528 Qz4c.
Definition store_term:Type:=(exp 64*mlstring)%type.
Definition write_path:Type:=(bool*list store_term)%type.
Definition join_paths (left right:list write_path):list write_path :=
flat_map (fun (row:write_path)=>let '(stops,terms):=row in if stops then [(true,terms)] else
map(fun tail=>(fst tail,(terms++snd tail)%list))right)left.
Fixpoint scalar_paths (p:prog 64):list write_path :=
match p with
|panLang.Return _=>[(true,[])]|panLang.Skip=>[(false,[])]
|panLang.Store addr (Var Local k)=>[(false,[(addr,k)])]
|Seq a b=>join_paths(scalar_paths a)(scalar_paths b)
|If _ a b=>(scalar_paths a++scalar_paths b)%list|_=>[] end.
Definition returned {A:Type} (r:option A):=match r with None=>false|Some _=>true end.
Definition apply_word (dst v:word 64) (m:word 64->word_lab 64) cell:=
if decide(cell=dst) then Word v else m cell.
Fixpoint replay_words (decode:store_term->word 64*word 64) (path:list store_term)
(m:word 64->word_lab 64):word 64->word_lab 64 :=
match path with []=>m|step::tl=>let '(addr,w):=decode step in replay_words decode tl (apply_word addr w m) end.
Lemma replay_words_app decode a b m:replay_words decode (a++b) m=replay_words decode b(replay_words decode a m).
Proof. revert m;induction a as [|step tl IH];intros m;cbn;[reflexivity|destruct(decode step);apply IH]. Qed.

Theorem returned_scalar_path {F} p terms:
scalar_writes p=Some terms ->forall (s t:state 64 F) r decode,
(forall (u:state 64 F) a k,locals u=locals s ->List.In(a,k)terms ->
eval u a=Some(ValWord(fst(decode(a,k)))) /\has_word u k (snd(decode(a,k)))) ->
evaluate(p,s)=(r,t) ->(r=None \/exists v,r=Some(panSem.Return v)) ->
exists path,List.In(returned r,path)(scalar_paths p) /\
memory t=replay_words decode path(memory s) /\(r=None ->locals t=locals s).
Proof.
revert terms;induction p;intros terms Q st fin out decode Read Run Ok;cbn [scalar_writes] in Q;try discriminate Q.
- rewrite evaluate_eqn in Run;injection Run as <- <-;exists [];cbn;auto.
- destruct e0;try discriminate Q;destruct v;try discriminate Q;injection Q as <-.
destruct(Read st e _ eq_refl (or_introl eq_refl)) as (Addr & V).
destruct(decode(e,_)) as [dst w] eqn:DE;cbn in Addr,V.
destruct Ok as [->|(v & ->)].
+ destruct(stored_word st fin e (Var Local m) dst w Addr V Run) as (_ & Hit & Miss).
eexists [(e,_)];split;[left;reflexivity|split;[|intros _;exact(proj1(store_keeps_bindings _ _ _ _ Run))]].
apply functional_extensionality;intros cell;cbn [replay_words];rewrite DE;unfold apply_word;destruct(decide _) as [->|D];auto.
+ rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite Addr,V in Run;cbn [ValWord flatten mem_stores] in Run;
unfold mem_store in Run;destruct(classical_dec _) in Run;discriminate Run.
- destruct(scalar_writes p1) as [l|] eqn:A;[|discriminate Q];destruct(scalar_writes p2) as [h|] eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p1,st)) as [[v|] u] eqn:L.
+ injection Run as <- <-;destruct(IHp1 l eq_refl st u _ decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto]) L Ok) as (path & In & M & Loc).
exists path;split;[apply List.in_flat_map;exists(true,path);split;[exact In|left;reflexivity]|auto].
+ destruct(IHp1 l eq_refl st u _ decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto]) L (or_introl eq_refl)) as (first & In & M & Loc).
specialize(Loc eq_refl);destruct(IHp2 h eq_refl u fin out decode ltac:(intros;apply Read;[congruence|apply List.in_or_app;auto]) Run Ok) as (last & In' & M' & Loc').
exists(first++last)%list;split;[apply List.in_flat_map;exists(false,first);split;[exact In|apply List.in_map_iff;exists(returned out,last);auto]|].
rewrite replay_words_app,<-M;split;[exact M'|intro E;rewrite(Loc' E);exact Loc].
- destruct(scalar_writes p1) as [l|] eqn:A;[|discriminate Q];destruct(scalar_writes p2) as [h|] eqn:B;[|discriminate Q];injection Q as <-.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval st e) as [[[w]| | ]|];try solve[injection Run as <- <-;destruct Ok as [Bad|(v & Bad)];discriminate Bad].
destruct(negb _);
[destruct(IHp1 l eq_refl st fin out decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto]) Run Ok) as (path & In & Rest)
|destruct(IHp2 h eq_refl st fin out decode ltac:(intros;apply Read;[assumption|apply List.in_or_app;auto]) Run Ok) as (path & In & Rest)];
exists path;split;[apply List.in_or_app;auto|exact Rest|apply List.in_or_app;auto|exact Rest].
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval st e);[destruct(_<=?_)|];injection Run as <- <-;
try solve[destruct Ok as [Bad|(v & Bad)];discriminate Bad];exists [];cbn;auto.
all:try discriminate.
all:intuition discriminate.
Qed.
End Qz540.

Module Qz541.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz528 Qz51c.
Import Qz540 Qz529.
Definition read_word {F} (s:state 64 F) e:word 64 :=
match eval s e with Some(Val(Word w))=>w|_=>n2w 0 end.
Definition read_term {F} (s:state 64 F) (step:store_term):word 64*word 64:=
(read_word s(fst step),read_word s(Var Local(snd step))).
Definition relink_variants {A} (a b c d e f g h i j:A):list(list A):=
[[a;b;c;d;e;h];[a;b;c;d;e;i];[a;b;c;d;e;j];
[a;b;c;f;g;h];[a;b;c;f;g;i];[a;b;c;f;g;j]].
Definition variants_from {A} (rows:list A):list(list A):=
match rows with
|[a;b;c;d;e;f;g;h;i;j]=>relink_variants a b c d e f g h i j|_=>[] end.
Definition relink_traces (tab nodes ni nl n p:word 64):=variants_from(relink_word_pairs tab nodes ni nl n p).
Lemma symbolic_relink_traces:map snd(scalar_paths relink_fields)=variants_from relink_write_terms.
Proof. vm_compute;reflexivity. Qed.
Lemma map_variants {A B} (f:A->B) rows:map(map f)(variants_from rows)=variants_from(map f rows).
Proof. do 10 (destruct rows as [|? rows];[reflexivity|]);destruct rows;reflexivity. Qed.
Fixpoint replay_links (path:list(word 64*word 64))(m:word 64->word_lab 64) :=
match path with []=>m|(dst,w)::tl=>replay_links tl(apply_word dst w m) end.
Lemma replay_read_terms decode path m:
replay_words decode path m=replay_links(map decode path)m.
Proof. revert m;induction path;intros m;cbn;[reflexivity|destruct(decode a);apply IHpath]. Qed.

Theorem relink_fields_path {F} (s t:state 64 F) tab nodes ni nl n p ret:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(relink_fields,s)=(Some(panSem.Return ret),t) ->
exists path,List.In path(relink_traces tab nodes ni nl n p) /\
memory t=replay_links path(memory s).
Proof.
intros T Ns I Leaf Sub Parent Run.
assert(Stable:forall(u:state 64 F) a k,locals u=locals s ->List.In(a,k)relink_write_terms ->
eval u a=Some(ValWord(fst(read_term s(a,k)))) /\has_word u k(snd(read_term s(a,k)))).
{ intros u a k Loc In;unfold relink_write_terms in In;cbn [List.In] in In.
assert(B:forall key v,has_word s key v->has_word u key v) by(unfold has_word;intros;rewrite Loc;assumption).
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-.
all:unfold read_term,read_word;cbn [fst snd];rewrite ?(node_field_eval s _ _ _ _ Ns I),?(node_field_eval s _ _ _ _ Ns Leaf),?(node_field_eval s _ _ _ _ Ns Sub),?(node_field_eval s _ _ _ _ Ns Parent),?(increment_eval s _ _ _ T);
cbn [eval];rewrite ?I,?Leaf,?Sub,?Parent;split;[first[apply node_field_eval;apply B;eassumption|apply increment_eval;apply B;exact T]|apply B;eassumption]. }
destruct(returned_scalar_path _ _ checked_relink_terms s t _ (read_term s) Stable Run (or_intror(ex_intro _ ret eq_refl))) as (terms & In & Mem & _).
exists(map(read_term s)terms);split;[|rewrite <-replay_read_terms;exact Mem].
assert(Symbolic:List.In terms (variants_from relink_write_terms)).
{ rewrite <-symbolic_relink_traces;apply List.in_map_iff;exists(true,terms);auto. }
assert(Concrete:map(read_term s)relink_write_terms=relink_word_pairs tab nodes ni nl n p).
{ unfold relink_write_terms,relink_word_pairs,read_term,read_word;cbn [map fst snd].
rewrite !(node_field_eval s _ _ _ _ Ns I),!(node_field_eval s _ _ _ _ Ns Leaf),!(node_field_eval s _ _ _ _ Ns Sub),!(node_field_eval s _ _ _ _ Ns Parent),(increment_eval s _ _ _ T).
cbn [eval];rewrite I,Leaf,Sub,Parent;reflexivity. }
unfold relink_traces;rewrite <-Concrete,<-map_variants;apply List.in_map;exact Symbolic.
Qed.
End Qz541.

Module Qz542.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53e Qz53f.
Import Qz541 Qz540.
Theorem relink_result_shape {F} (s t:state 64 F) tab nodes ni nl n p ret:
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
exists left right addr,
((left=nl /\ right=n) \/ (left=n /\ right=nl)) /\
(addr=(tab+n2w 56)%w \/ addr=node_field_word nodes p(n2w 8) \/ addr=node_field_word nodes p(n2w 16)) /\
memory t=replay_links [(node_field_word nodes ni(n2w 0),p);(node_field_word nodes nl(n2w 0),ni);
(node_field_word nodes n(n2w 0),ni);(node_field_word nodes ni(n2w 8),left);
(node_field_word nodes ni(n2w 16),right);(addr,ni)](memory s).
Proof.
intros T Read I Leaf Sub Parent Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(table_arg 40))relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u) in Run end.
destruct(relink_fields_path mid t tab nodes ni nl n p _ ltac:(apply bind_other;[discriminate|exact T])
ltac:(apply bind_same) ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact Leaf])
ltac:(apply bind_other;[discriminate|exact Sub]) ltac:(apply bind_other;[discriminate|exact Parent]) Run) as (path & In & Mem).
unfold relink_traces,variants_from,relink_variants,relink_word_pairs in In;cbn [List.In] in In.
repeat destruct In as [Eq|In];try contradiction;subst path.
all:do 3 eexists;split;[|split;[|exact Mem]];auto.
Qed.
End Qz542.

Module Qz543.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53e Qz53f.
Import Qz542 Qz541 Qz540.
Lemma node_address_unique nodes (order:word 64) cap i j x y:
w2n nodes+(cap+1)*32<=w2n order ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->
node_field_word nodes i(n2w x)=node_field_word nodes j(n2w y) ->i=j /\ x=y.
Proof.
intros Room I J X Y E;pose proof(w2n_lt order) as Lim;apply(f_equal w2n) in E.
assert(Small:forall off,off<32 ->w2n(n2w off:word 64)=off) by
(intros off Bound;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(bounded_node_field nodes i (n2w x) cap),(bounded_node_field nodes j (n2w y) cap) in E;
try rewrite Small by assumption;try lia.
rewrite !Small in E by assumption;assert(A:w2n i=w2n j) by lia;split;[rewrite <-(n2w_w2n i),<-(n2w_w2n j),A;reflexivity|lia].
Qed.

Theorem installed_split_links {F} (s t:state 64 F) tab nodes order cap ni nl n p ret :
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
ni<>nl ->ni<>n ->nl<>n ->ni<>p ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
node_link t nodes ni 0 p /\node_link t nodes nl 0 ni /\node_link t nodes n 0 ni /\
((node_link t nodes ni 8 nl /\node_link t nodes ni 16 n) \/
(node_link t nodes ni 8 n /\node_link t nodes ni 16 nl)) /\
(gas_cell t tab 56=Word ni \/node_link t nodes p 8 ni \/node_link t nodes p 16 ni).
Proof.
intros (Low & Room & Limit) BI BL BN BP D1 D2 D3 D4 T R I L S P Run.
destruct(relink_result_shape _ _ _ _ _ _ _ _ _ T R I L S P Run) as (lo & hi & dst & Pair & Target & Mem).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(NoAlias:forall i j x y,w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->(i<>j \/ x<>y) ->
node_field_word nodes i(n2w x)<>node_field_word nodes j(n2w y)).
{ intros i j x y Bi Bj Bx By Diff Eq;destruct(node_address_unique _ _ _ _ _ _ _ Room Bi Bj Bx By Eq);tauto. }
assert(Away:forall i x,w2n i<=cap ->x<32 ->(i<>p \/ (x<>8 /\ x<>16)) ->node_field_word nodes i(n2w x)<>dst).
{ intros i x B X D;destruct Target as [->|[->| ->]].
- intro Eq;apply (header_outside_nodes tab nodes cap i (n2w x) 56 Sep B);[rewrite w2n_n2w,N.mod_small;[exact X|change(x<18446744073709551616);lia]|reflexivity|symmetry;exact Eq].
- apply NoAlias;try assumption;try reflexivity;tauto.
- apply NoAlias;try assumption;try reflexivity;tauto. }
assert(Hit:memory t dst=Word ni) by(rewrite Mem;cbn [replay_links];unfold apply_word at 1;destruct(decide _);congruence).
assert(Fields:node_link t nodes ni 0 p /\node_link t nodes nl 0 ni /\node_link t nodes n 0 ni /\
node_link t nodes ni 8 lo /\node_link t nodes ni 16 hi).
{ unfold node_link;rewrite Mem;cbn [replay_links];unfold apply_word;repeat split;
repeat match goal with |-context[if decide(?a = ?b) then _ else _]=>
first[is_var b;let D:=fresh in assert(D:a<>b) by(apply Away;try assumption;try reflexivity;intuition discriminate);destruct(decide(a=b));[contradiction|clear D]
|constr_eq a b;destruct(decide(a=b));[|contradiction]
|let D:=fresh in assert(D:a<>b) by(apply NoAlias;try assumption;try reflexivity;intuition discriminate);destruct(decide(a=b));[contradiction|clear D]] end;reflexivity. }
destruct Fields as (F1 & F2 & F3 & F4 & F5);repeat split;try assumption.
- destruct Pair as [(-> & ->)|(-> & ->)];auto.
- unfold node_link,gas_cell;destruct Target as [->|[->| ->]];auto.
Qed.
End Qz543.

Module Qz544.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz51b Qz526.
Import Qz527 Qz543 Qz538 Qz51c.
Definition internal_cells (nodes idx cell:word 64):=exists off,List.In off [0;8;16;24] /\cell=node_field_word nodes idx(n2w off).
Lemma initialized_word_elsewhere nodes idx bit cell old:
~internal_cells nodes idx cell ->initialized_word internal_fields nodes idx bit cell old=old.
Proof.
intro Outside;assert(D:forall k,List.In k [0;8;16;24] ->cell<>node_field_word nodes idx(n2w k))
by(intros k In Eq;apply Outside;exists k;auto).
cbn [internal_fields initialized_word];
destruct(decide(cell=node_field_word nodes idx(n2w 24)));[exfalso;eapply D;[right;right;right;left;reflexivity|eassumption]|].
destruct(decide(cell=node_field_word nodes idx(n2w 16)));[exfalso;eapply D;[right;right;left;reflexivity|eassumption]|].
destruct(decide(cell=node_field_word nodes idx(n2w 8)));[exfalso;eapply D;[right;left;reflexivity|eassumption]|].
destruct(decide(cell=node_field_word nodes idx(n2w 0)));[exfalso;eapply D;[left;reflexivity|eassumption]|reflexivity].
Qed.
Theorem unused_internal_frame {F} (s t:state 64 F) tab nodes order next cap bit ret:
array_ranges tab nodes order cap ->w2n next<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next(n2w cap) ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next /\node_link t nodes next 24 bit /\
(forall off,off<64 ->gas_cell t tab off=gas_cell s tab off) /\
(forall i off,w2n i<=cap ->i<>next ->off<32 ->
memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory t(order_slot order j)=memory s(order_slot order j)).
Proof.
intros Layout Next Code T Bit Head Ns Run;pose proof Layout as (Lo & NR & OR).
assert(Small:cap<dimword 64) by(change(w2n heap_limit) with 2952790016 in OR;change(dimword 64) with 18446744073709551616;lia).
assert(Bound:w2n next<=w2n(n2w cap:word 64)) by(rewrite w2n_n2w,N.mod_small by exact Small;exact Next).
destruct(unused_internal_words _ _ _ _ _ _ _ _ Code T Bit Head Bound Ns Run) as (Id & Mem).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 64)%w ->~internal_cells nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,initialized_word_elsewhere by exact Out;destruct(decide _);congruence. }
split;[exact Id|split;[unfold node_link;rewrite Mem,checked_internal_field by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+ intro Eq;apply(proj1(offset_equal tab off 64 ltac:(change(off<18446744073709551616);lia) ltac:(reflexivity))) in Eq;lia.
+ intros(k & In & Eq);assert(K:k<32) by(cbn [List.In] in In;lia).
exact(header_outside_nodes tab nodes cap next (n2w k) off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia]) ltac:(lia) Eq).
- split.
+ intros i off I Diff O;apply Keep.
* intro Eq;apply (header_outside_nodes tab nodes cap i (n2w off) 64 Sep I ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia]) ltac:(reflexivity));symmetry;exact Eq.
* intros(k & In & Eq);apply Diff;apply(proj1(node_address_unique nodes order cap i next off k NR I Next O ltac:(cbn [List.In] in In;lia) Eq)).
+ intros j J;apply Keep.
* intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ OR J) in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;
change(w2n(n2w 64:word 64)) with 64 in Eq;change(dimword 64) with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
* intros(k & In & Eq);apply(proj1(compacted_node_separate tab nodes order cap next next j k Layout Next Next J ltac:(cbn [List.In] in In;lia)));symmetry;exact Eq.
Qed.
End Qz544.

Module Qz545.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a Qz15a Qz51d.
Import Qz544.
Lemma leaf_mark_other {F} (s t:state 64 F) tab nodes idx bytes pos order ret :
has_word s (strlit "t") tab -> has_word s (strlit "nodes") nodes -> has_word s (strlit "n") idx ->
has_word s (strlit "klen") bytes -> has_word s (strlit "pos") pos ->
memaddrs s (tab+n2w 48)%w -> gas_cell s tab 48=panSem.Word order ->
let tag:=node_field_word nodes idx (n2w 24) in let ordinal:=order_slot order pos in
(tab+n2w 48)%w<>tag -> tag<>ordinal -> tag<>(tab+n2w 24)%w -> ordinal<>(tab+n2w 24)%w ->
evaluate(leaf_mark_code,s)=(Some(panSem.Return ret),t) ->
forall a,a<>tag ->a<>ordinal ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros T B I K P Dom Old tag ordinal Sep0 Sep1 Sep2 Sep3 E;rewrite leaf_mark_shape in E.
destruct (return_after_store _ _ _ _ _ _ E) as (u & Mark & Tail).
assert (Bits:eval s key_bit_count=Some(ValWord(bytes*n2w 8)%w)) by (cbn [key_bit_count eval extra.OPT_MMAP];rewrite K;reflexivity).
destruct (stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ (n2w 24) B I) Bits Mark) as (Mapped & Tag & Other).
destruct (store_keeps_bindings _ _ _ _ Mark) as (Lu & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Mark)) as Du.
assert (Tab:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Ord:eval u (table_arg 48)=Some(ValWord order)).
{ apply (header_read_at _ _ _ _ Tab);[rewrite Du;exact Dom|unfold gas_cell;rewrite Other by exact Sep0;exact Old]. }
assert (Pu:has_word u (strlit "pos") pos) by (unfold has_word;rewrite Lu;exact P).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I).
destruct (return_after_store _ _ _ _ _ _ Tail) as (v & Index & Tail2).
destruct (stored_word _ _ _ (Var Local(strlit "n")) _ _ (order_address_eval _ _ _ Ord Pu) Iu Index) as (_ & At & NotAt).
destruct (store_keeps_bindings _ _ _ _ Index) as (Lv & _).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv;exact Tab).
assert (Pv:has_word v (strlit "pos") pos) by (unfold has_word;rewrite Lv;exact Pu).
destruct (return_after_store _ _ _ _ _ _ Tail2) as (z & Count & End).
destruct (stored_word _ _ _ _ _ _ (increment_eval v _ _ (n2w 24) Tv) (increment_eval v _ _ (n2w 1) Pv) Count) as (_ & New & NotCount).
destruct (store_keeps_bindings _ _ _ _ Count) as (Lz & _).
rewrite evaluate_eqn in End;cbn [evaluate_body eval] in End;rewrite Lz,Lv,Lu,I in End;destruct (_<=?_) in End;[injection End as <- <-|discriminate End].
intros a Dt Do Dc;change(memory z a=memory s a);rewrite NotCount,NotAt,Other by assumption;reflexivity.
Qed.

Lemma leaf_after_copy_other {F} (s t:state 64 F) tab nodes idx bytes value pos order cap ret:
array_ranges tab nodes order cap -> w2n idx<=cap -> w2n pos<=cap ->
has_word s (strlit "t") tab -> has_word s (strlit "n") idx -> has_word s (strlit "klen") bytes ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_table_slot s tab 40 nodes -> leaf_table_slot s tab 24 pos -> leaf_table_slot s tab 48 order ->
evaluate(leaf_after_copy,s)=(Some(panSem.Return ret),t) ->
forall a,~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->
memory t a=memory s a.
Proof.
intros Layout Ix Bound T I K V (Dn & Mn) Count Ord Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (v & last & Read & Body & ->).
change (eval s (table_arg 40)=Some v) in Read;rewrite (header_read_at _ _ _ _ T Dn Mn) in Read;injection Read as <-.
set (one:=set_var (strlit "nodes") (ValWord nodes) s) in *.
assert (B:has_word one (strlit "nodes") nodes) by apply bind_same.
assert (I1:has_word one (strlit "n") idx) by (apply bind_other;[discriminate|exact I]).
destruct (return_after_store _ _ _ _ _ _ Body) as (u & S0 & Tail).
pose proof (leaf_node_header_store one u tab nodes order idx cap (n2w 0) (Const(n2w 0)) _ Layout Ix ltac:(reflexivity) B I1 eq_refl S0) as F0.
destruct F0 as (Lu & Du & Hu).
assert (Bu:has_word u (strlit "nodes") nodes) by (unfold has_word;rewrite Lu;exact B).
assert (Iu:has_word u (strlit "n") idx) by (unfold has_word;rewrite Lu;exact I1).
assert (Vu:eval u (Var Local(strlit "value"))=Some(Val value)) by (cbn [eval];rewrite Lu;unfold one;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & S8 & More).
destruct (leaf_node_header_store u z tab nodes order idx cap (n2w 8) _ _ Layout Ix ltac:(reflexivity) Bu Iu Vu S8) as (Lz & Dz & Hz).
assert (Tz:has_word z (strlit "t") tab) by (unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ More) as (v & fin & Read & Writes & ->).
change (eval z (table_arg 24)=Some v) in Read.
assert (CountZ:leaf_table_slot z tab 24 pos).
{ destruct Count as (D & C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite (header_read_at _ _ _ _ Tz (proj1 CountZ) (proj2 CountZ)) in Read;injection Read as <-.
set (pre:=set_var (strlit "pos") (ValWord pos) z) in *.
assert (P:has_word pre (strlit "pos") pos) by apply bind_same.
assert (Bp:has_word pre (strlit "nodes") nodes) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Bu]).
assert (Ip:has_word pre (strlit "n") idx) by (apply bind_other;[discriminate|unfold has_word;rewrite Lz;exact Iu]).
destruct (return_after_store _ _ _ _ _ _ Writes) as (endst & S16 & Mark).
destruct (leaf_node_header_store pre endst tab nodes order idx cap (n2w 16) (Var Local(strlit "pos")) _ Layout Ix ltac:(reflexivity) Bp Ip P S16) as (Le & De & He).
assert (OrdE:leaf_table_slot endst tab 48 order).
{ destruct Ord as (D & C);split;[rewrite De;change (memaddrs z (tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change (gas_cell z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
intros a Outside DOrd DCount;assert(D:forall k,List.In k [0;8;16;24] ->a<>node_field_word nodes idx(n2w k))
by(intros k In Eq;apply Outside;exists k;auto).
destruct(leaf_allocation_separation tab nodes order cap idx pos Layout Ix Bound) as (Sep & Sep1 & Sep2 & Sep3 & _).
assert(O:memory fin a=memory endst a).
{ apply(leaf_mark_other endst fin tab nodes idx bytes pos order ret);try assumption;try exact(proj1 OrdE);try exact(proj2 OrdE);
try solve[apply D;cbn;auto 6];unfold has_word;rewrite Le;
first[exact Bp|exact Ip|exact P|apply bind_other;[discriminate|first[exact Tz|unfold has_word;rewrite Lz,Lu;apply bind_other;[discriminate|exact K]]]]. }
change(memory fin a=memory s a);rewrite O;
rewrite(store_scalar_other pre endst _ (Var Local(strlit "pos")) _ (Word pos) (node_field_eval pre _ _ _ (n2w 16) Bp Ip) P S16 a (D 16 ltac:(cbn;auto))).
change(memory z a=memory s a);rewrite(store_scalar_other u z _ (Var Local(strlit "value")) _ value (node_field_eval u _ _ _ (n2w 8) Bu Iu) Vu S8 a (D 8 ltac:(cbn;auto))).
exact(store_scalar_other one u _ (panLang.Const(n2w 0)) _ (Word(n2w 0)) (node_field_eval one _ _ _ (n2w 0) B I1) eq_refl S0 a (D 0 ltac:(cbn;auto))).
Qed.
End Qz545.

Module Qz546.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a Qz15a Qz51d.
Import Qz545 Qz544.
Theorem constructed_leaf_other {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a ->~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V (Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord) Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (len & last & Read & Tail & ->).
rewrite (header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
set (one:=set_var (strlit "klen") (ValWord(n2w size)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (w & fin & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T1 (proj1 Str) (proj2 Str)) in Read;injection Read as <-.
set (two:=set_var (strlit "stride") (ValWord(n2w stride)) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
assert (I2:has_word two (strlit "n") idx) by (repeat (apply bind_other;[discriminate|]);exact I).
assert (K2:has_word two (strlit "klen") (n2w size)) by (apply bind_other;[discriminate|apply bind_same]).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit leaf_copy eq_refl) Body) as (u & Copy & Stores).
assert (Id:has_word two (strlit "n") (n2w(w2n idx))) by (now rewrite n2w_w2n).
destruct (leaf_key_copy two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & Upper & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact (leaf_after_copy_other u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores a Out Dist CountDist).
Qed.
End Qz546.

Module Qz547.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz546 Qz544.
Lemma next_leaf_layout {F} (s:state 64 F) tab keys nodes order pos size stride cap idx:
insertion_table_layout s tab keys nodes order pos size stride cap ->w2n idx<=cap ->
leaf_array_layout s tab idx size stride keys nodes order pos cap.
Proof.
intros (Ranges & Low & Room & P & Width & Len & Str & Key & Ns & Count & Ord) I.
pose proof Ranges as (_ & NR & OR);change(w2n heap_limit) with 2952790016 in OR.
assert(Times:w2n idx*stride<=cap*stride) by(apply N.mul_le_mono_r;exact I).
unfold leaf_array_layout;repeat first [assumption|split|solve[change(dimword 64) with 18446744073709551616;nia]|lia].
Qed.
Theorem unused_leaf_other {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a ->~internal_cells nodes next a ->a<>order_slot order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(constructed_leaf_other pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp
(next_leaf_layout pre tab keys nodes order pos size stride cap next LayoutP Ix) Tail a Above Out Entry CountDist).
Qed.
End Qz547.

Module Qz548.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53e Qz53f.
Theorem insertion_relink_values {F} (s t:state 64 F) tab nodes ni nl n p ret:
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(relink_word_pairs tab nodes ni nl n p).
Proof.
intros T Read I Leaf Sub Parent Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(table_arg 40))relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u) in Run end.
exact(relink_value_footprint mid t tab nodes ni nl n p _ ltac:(apply bind_other;[discriminate|exact T])
ltac:(apply bind_same) ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact Leaf])
ltac:(apply bind_other;[discriminate|exact Sub]) ltac:(apply bind_other;[discriminate|exact Parent]) Run).
Qed.
End Qz548.

Module Qz549.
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
Import Qz178.
Import asm.
Definition byte_bit_test (x j:exp 64):exp 64:=
Cmp NotEqual (Op And [panLang.Shift ast.Lsr x (Op Sub [panLang.Const(n2w 7);j]);panLang.Const(n2w 1)]) (panLang.Const(n2w 0)).
Definition byte_test_word (x j:N):word 64:=
let shift:=w2n((n2w 7:word 64)-n2w j)%w in
if bool_decide(word_and(word_lsr(n2w x:word 64)shift)(n2w 1)=n2w 0) then n2w 0 else n2w 1.
Lemma byte_test_eval {F} (s:state 64 F) x j:
j<8 ->has_word s(strlit "x")(n2w x) ->has_word s(strlit "j")(n2w j) ->
eval s(byte_bit_test (Var Local(strlit "x"))(Var Local(strlit "j")))=Some(ValWord(byte_test_word x j)).
Proof.
intros Bound X J;cbn [byte_bit_test eval extra.OPT_MMAP];rewrite X,J.
assert(Cases:j=0 \/j=1 \/j=2 \/j=3 \/j=4 \/j=5 \/j=6 \/j=7) by lia.
unfold byte_test_word;set(z:=bool_decide(word_and(word_lsr(n2w x:word 64)(w2n((n2w 7:word 64)-n2w j)%w))(n2w 1)=n2w 0)).
transitivity(Some(ValWord(if negb z then (n2w 1:word 64) else n2w 0)));[|destruct z;reflexivity].
unfold z;repeat destruct Cases as [->|Cases];try subst j;reflexivity.
Qed.

Definition byte_hit x j:=bool_decide(byte_test_word x j<>n2w 0).
Definition bit_positions:list N:=[0;1;2;3;4;5;6;7].
Example all_nonzero_bytes_hit:
forallb(fun k=>existsb(byte_hit(N.of_nat k))bit_positions)(seq 1 255)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma nonzero_byte_position x:0<x<256 ->exists j,j<8 /\byte_test_word x j<>n2w 0.
Proof.
intros Range;pose proof all_nonzero_bytes_hit as All;apply List.forallb_forall with (x:=N.to_nat x) in All.
- rewrite N2Nat.id in All;apply List.existsb_exists in All as (j & In & Hit).
exists j;split;[unfold bit_positions in In;cbn [List.In] in In;lia|unfold byte_hit in Hit;apply bool_decide_spec in Hit;exact Hit].
- apply List.in_seq;lia.
Qed.
End Qz549.

Module Qz54a.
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
Lemma bit_body_fallthrough {F} (s t:state 64 F) x j r:
j<8 ->has_word s(strlit "x")(n2w x) ->has_word s(strlit "j")(n2w j) ->
evaluate(bit_body,s)=(r,t) ->match r with None=>byte_test_word x j=n2w 0
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Bound X J Run.
let term:=eval cbv [bit_body first_loop diff_body scan_body guestFn_htab_first_diff panLang.body] in bit_body in change bit_body with term in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body] in Run.
fold (byte_bit_test(Var Local(strlit "x"))(Var Local(strlit "j"))) in Run;rewrite(byte_test_eval s x j Bound X J) in Run.
cbn [ValWord] in Run;destruct(bool_decide(byte_test_word x j=n2w 0)) eqn:Zero.
- apply bool_decide_spec in Zero;cbn [negb] in Run;rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run;
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];injection Run as <- <-;auto.
- cbn [negb] in Run;rewrite(evaluate_eqn(panLang.Return _)) in Run;cbn [evaluate_body] in Run;
destruct(eval _ _);[destruct(_<=?_)|];injection Run as <- <-;exact Logic.I.
Qed.

Lemma bit_loop_reaches_hit {F} (s t:state 64 F) x j hit:
j<=hit ->hit<8 ->byte_test_word x hit<>n2w 0 ->
has_word s(strlit "x")(n2w x) ->has_word s(strlit "j")(n2w j) ->
evaluate(While bit_guard bit_body,s)<>(None,t).
Proof.
remember(clock s) as fuel;revert s Heqfuel j;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> j Before End Hit X J Run.
assert(Go:j<8) by lia.
assert(G:eval s bit_guard=Some(ValWord(n2w 1))).
{ cbn [bit_guard local_arg eval];rewrite J;cbn [ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64) with 18446744073709551616;lia).
change(INT_MIN 64) with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 j);[lia|].
change(9223372036854775808<=?8) with false;assert(K:(Z.of_N j <? Z.of_N 8)%Z=true) by(apply Z.ltb_lt;lia);change(Some(ValWord(if (Z.of_N j <? Z.of_N 8)%Z then (n2w 1:word 64) else n2w 0))=Some(ValWord(n2w 1)));rewrite K;reflexivity. }
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite G in Run;cbn [ValWord] in Run;
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Zero;[discriminate Run|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in Run.
pose proof(counter_effect_sound (strlit "j") bit_body 1 eq_refl (dec_clock s) _ J) as Step.
pose proof(acts_keep (strlit "x") bit_body eq_refl (dec_clock s) _ X) as Keep.
destruct(evaluate(bit_body,dec_clock s)) as [rr u] eqn:B;pose proof(bit_body_fallthrough (dec_clock s) u x j rr Go X J B) as Fall.
destruct rr as [[]|];try discriminate Run;try contradiction.
cbn [effect_post] in Keep,Step;rewrite word_add_n2w in Step;pose proof(evaluate_clock _ _ _ _ B) as Cl;cbn [clock dec_clock set_clock] in Cl.
assert(j<>hit) by(intros ->;contradiction).
exact(IH (clock u) ltac:(lia) u eq_refl (j+1) ltac:(lia) End Hit Keep Step Run).
Qed.
Corollary nonzero_bit_search {F} (s t:state 64 F) x:
0<x<256 ->has_word s(strlit "x")(n2w x) ->has_word s(strlit "j")(n2w 0) ->
evaluate(While bit_guard bit_body,s)<>(None,t).
Proof. intros Range X J;destruct(nonzero_byte_position x Range) as (h & End & Hit);exact(bit_loop_reaches_hit s t x 0 h (N.le_0_l h) End Hit X J). Qed.
End Qz54a.

Module Qz54b.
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
Import Qz54a Qz50 Qz159 Qz3e.
Lemma different_byte_exits {F} (s t:state 64 F) x:
0<x<256 ->eval s byte_diff=Some(ValWord(n2w x)) ->evaluate(diff_body,s)<>(None,t).
Proof.
intros Range Diff Run;rewrite diff_structure in Run;destruct(normal_decl _ _ _ _ _ _ Run) as (v & fin & V & SeqRun & _).
rewrite Diff in V;injection V as <-;set(mid:=set_var(strlit "x")(ValWord(n2w x))s) in *.
rewrite evaluate_eqn in SeqRun;cbn [evaluate_body] in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(If branch_guard bit_search panLang.Skip,mid)) as [[rr|] u] eqn:IfRun;[discriminate SeqRun|].
assert(X:has_word mid(strlit "x")(n2w x)) by apply bind_same.
assert(Nz:(n2w x:word 64)<>n2w 0) by(intro Eq;apply(f_equal w2n) in Eq;rewrite w2n_n2w,N.mod_small in Eq;[change(x=0) in Eq;lia|change(x<18446744073709551616);lia]).
rewrite evaluate_eqn in IfRun;cbn [evaluate_body branch_guard local_arg eval] in IfRun;rewrite X in IfRun;cbn [ValWord word_cmp] in IfRun.
destruct(bool_decide((n2w x:word 64)=n2w 0)) eqn:Test;[apply bool_decide_spec in Test;contradiction|].
change(evaluate(bit_search,mid)=(None,u)) in IfRun.
destruct(normal_decl _ _ _ _ _ _ IfRun) as (z & last & [= <-] & Loop & _).
lazymatch type of Loop with evaluate(_,?st)=_=>exact(nonzero_bit_search st last x Range ltac:(apply bind_other;[discriminate|exact X]) (bind_same _ _ _) Loop) end.
Qed.

Definition byte_witness {F} (base:state 64 F) a b index :=
forall(u:state 64 F),state_frame u=state_frame base ->has_word u(strlit "a")a ->has_word u(strlit "b")b ->
has_word u(strlit "i")(n2w index) ->exists x,0<x<256 /\eval u byte_diff=Some(ValWord(n2w x)).
Lemma different_byte_loop {F} (base s t:state 64 F) a b i hit size:
code s=guest_table ->state_frame s=state_frame base ->
byte_witness base a b hit ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->
i<=hit ->hit<size ->size<dimword 64 ->cursor s(strlit "i")(strlit "key_len") i size ->
evaluate(While diff_guard diff_body,s)<>(None,t).
Proof.
remember(clock s) as fuel;revert s Heqfuel i;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> i Code Frame Witness A B Before End Fit (I & L) Run.
assert(G:eval s diff_guard=Some(ValWord(n2w 1))).
{ cbn [diff_guard local_arg eval];rewrite I,L;cbn [ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w,!N.mod_small by lia;
destruct(N.ltb_spec i size);[reflexivity|lia]. }
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite G in Run;cbn [ValWord] in Run;
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run.
destruct(clock s=?0) eqn:Z;[discriminate Run|apply N.eqb_neq in Z];rewrite fix_clock_evaluate in Run.
pose proof(diff_effect (F:=F) (strlit "i") (fun w=>(w+n2w 1)%w) ltac:(discriminate) ltac:(discriminate) eq_refl
(acts_checked (strlit "i") advance_byte 1 eq_refl) (dec_clock s) _ I) as Inc.
destruct(evaluate(diff_body,dec_clock s)) as [[rr|] u] eqn:Body;[destruct rr|];try discriminate Run;try contradiction;
try solve[exact(diff_body_no_break _ _ Body)].
assert(Dist:i<>hit).
{ intros ->;destruct(Witness (dec_clock s) Frame A B I) as (x & Range & Eval);exact(different_byte_exits _ _ _ Range Eval Body). }
pose proof(@read_only_observation F _ (fun y=>y) (fun _=>false) ltac:(intros f Bad;discriminate Bad) diff_body eq_refl (dec_clock s) u _ Code Body) as Fu.
pose proof(evaluate_clock _ _ _ _ Body) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite word_add_n2w in Inc.
apply(IH (clock u) ltac:(lia) u eq_refl (i+1) (eq_trans(evaluate_code_invariant _ _ _ _ Body) Code) (eq_trans Fu Frame) Witness);
try lia;try exact Run;unfold cursor,has_word in *;try split;try exact Inc;
first[rewrite(framed_sound (strlit "a") diff_body eq_refl _ _ _ Body Logic.I);exact A
|rewrite(framed_sound (strlit "b") diff_body eq_refl _ _ _ Body Logic.I);exact B
|rewrite(framed_sound (strlit "key_len") diff_body eq_refl _ _ _ Body Logic.I);exact L].
Qed.
End Qz54b.

Module Qz54c.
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
Import Qz54a Qz50 Qz159 Qz3e.
Import Qz54b.
Definition loaded_byte {F} (s:state 64 F) a:=mem_load_byte(memory s)(memaddrs s)(be s)a.
Lemma byte_xor_range (x y:word 8):x<>y ->0<N.lxor(w2n x)(w2n y)<256.
Proof.
intro D;assert(Pos:N.lxor(w2n x)(w2n y)<>0) by
(intro Zero;apply (proj1(N.lxor_eq_0_iff _ _)) in Zero;apply D;rewrite <-(n2w_w2n x),<-(n2w_w2n y),Zero;reflexivity).
pose proof(w2n_lt x) as X;pose proof(w2n_lt y) as Y;change(dimword 8) with 256 in X,Y.
pose proof(N.log2_lxor(w2n x)(w2n y)) as Bound.
pose proof(N.log2_le_mono (w2n x) 255 ltac:(lia)) as LX;pose proof(N.log2_le_mono (w2n y) 255 ltac:(lia)) as LY.
change(N.log2 255) with 7 in LX,LY.
set(v:=N.lxor(w2n x)(w2n y)) in *;assert(G:0<v) by lia;pose proof(N.log2_spec v G) as Spec.
pose proof(N.pow_le_mono_r 2 (N.succ(N.log2 v)) 8 ltac:(lia) ltac:(lia));change(2^8) with 256 in H;lia.
Qed.
Lemma mismatching_loaded_bytes {F} (s:state 64 F) a b index x y:
loaded_byte s (a+n2w index)%w=Some x ->loaded_byte s (b+n2w index)%w=Some y ->x<>y ->
byte_witness s a b index.
Proof.
intros AX BY Dist u Fr A B I;exists(N.lxor(w2n x)(w2n y));split;[apply byte_xor_range,Dist|].
assert(M:memory u=memory s) by exact(f_equal (@memory 64 F) Fr).
assert(Dom:memaddrs u=memaddrs s) by exact(f_equal (@memaddrs 64 F) Fr).
assert(Endian:be u=be s) by exact(f_equal (@be 64 F) Fr).
assert(Probe:forall key addr w,has_word u key addr ->loaded_byte s(addr+n2w index)%w=Some w ->
eval u(LoadByte(Op Add[Var Local key;Var Local(strlit "i")]))=Some(ValWord(w2w w))).
{ intros key addr w V R;cbn [eval extra.OPT_MMAP];rewrite V,I.
change(match mem_load_byte(memory u)(memaddrs u)(be u)(addr+(n2w index+n2w 0))%w with
|Some z=>Some(ValWord(w2w z:word 64))|None=>None end=Some(ValWord(w2w w))).
rewrite (proj1 WORD_ADD_0),M,Dom,Endian;unfold loaded_byte in R;rewrite R;reflexivity. }
unfold byte_diff,probe,read_address,local_arg;cbn [eval extra.OPT_MMAP] in Probe |- *.
rewrite(Probe _ _ _ A AX),(Probe _ _ _ B BY).
change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some(ValWord(n2w(N.lxor(w2n x)(w2n y)))):Prop).
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64)) with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x) as X;pose proof(w2n_lt y) as Y;change(dimword 8) with 256 in X,Y;change(dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
End Qz54c.

Module Qz54d.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz51b Qz526.
Import Qz527 Qz543 Qz538 Qz51c.
Import alignment.
Import Qz544 Qz529 Qz548 Qz54c.
Definition away_from_links tab nodes cap (cell:word 64):=
(forall off,off<=64 ->cell<>(tab+n2w off)%w) /\
(forall idx off,w2n idx<=cap ->off<32 ->cell<>node_field_word nodes idx(n2w off)).
Lemma key_byte_away tab nodes order cap a:array_ranges tab nodes order cap ->
w2n tab+88<=w2n a ->w2n a<w2n nodes ->away_from_links tab nodes cap(byte_align a).
Proof.
intros (_ & Room & _) Lo Hi;assert(Lane:w2n(byte_align a)=w2n a/8*8) by(unfold byte_align;rewrite w2n_align;reflexivity).
split.
- intros off Fit E;apply(f_equal w2n) in E;rewrite(frame_slot_offset tab off ltac:(pose proof(w2n_lt a);lia)) in E;lia.
- intros idx off B O E;apply(f_equal w2n) in E;
assert(Small:w2n(n2w off:word 64)=off) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(bounded_node_field nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia) B ltac:(lia)) in E;lia.
Qed.
Lemma frame_byte_from_cell {F} prog (s t:state 64 F) r a:evaluate(prog,s)=(r,t) ->
memory t(byte_align a)=memory s(byte_align a) ->loaded_byte t a=loaded_byte s a.
Proof. intros Run Keep;destruct(evaluate_invariants _ _ _ _ Run) as (D & _ & E & _);unfold loaded_byte,mem_load_byte;rewrite Keep,D,E;reflexivity. Qed.
Theorem unused_internal_bytes {F} (s t:state 64 F) tab nodes order next cap bit ret:
array_ranges tab nodes order cap ->w2n next<=cap ->
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next(n2w cap) ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall a,away_from_links tab nodes cap(byte_align a) ->loaded_byte t a=loaded_byte s a.
Proof.
intros (_ & _ & OR) Next Code T Bit Head Ns Run a (Header & Nodes).
assert(Small:cap<dimword 64) by(change(w2n heap_limit) with 2952790016 in OR;change(dimword 64) with 18446744073709551616;lia).
destruct(unused_internal_words _ _ _ _ _ _ _ _ Code T Bit Head ltac:(rewrite w2n_n2w,N.mod_small by exact Small;exact Next) Ns Run) as (_ & Mem).
apply(frame_byte_from_cell _ _ _ _ _ Run);rewrite Mem,initialized_word_elsewhere.
- destruct(decide _) as [Eq|];[exfalso;apply(Header 64 ltac:(lia));exact Eq|reflexivity].
- intros (off & In & Eq);apply(Nodes next off Next ltac:(cbn [List.In] in In;lia));exact Eq.
Qed.
Theorem relink_bytes {F} (s t:state 64 F) tab nodes cap ni nl n p ret:
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
forall a,away_from_links tab nodes cap(byte_align a) ->loaded_byte t a=loaded_byte s a.
Proof.
intros BI BL BN BP T B I L N P Run a (Header & Nodes);apply(frame_byte_from_cell _ _ _ _ _ Run).
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T B I L N P Run(byte_align a)) as [Same|(w & V & In)];[exact Same|exfalso].
unfold relink_word_pairs in In;cbn [List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply(f_equal fst) in Eq;cbn [fst] in Eq.
all:first[match type of Eq with node_field_word _ ?idx(n2w ?off)=_=>apply(Nodes idx off ltac:(assumption) ltac:(lia));symmetry;exact Eq end|apply(Header 56 ltac:(lia));symmetry;exact Eq].
Qed.
End Qz54d.

Module Qz54e.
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
Definition matches_testbit (x j:N) :=
Bool.eqb (byte_hit x j) (N.testbit x (7-j)).
Example reflected_byte_bits:
forallb(fun x=>forallb(matches_testbit(N.of_nat x))bit_positions)(seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma byte_hit_testbit x j:x<256 -> j<8 ->
byte_hit x j=N.testbit x (7-j).
Proof.
intros X J;pose proof reflected_byte_bits as All.
apply List.forallb_forall with (x:=N.to_nat x) in All;[|apply List.in_seq;lia].
apply List.forallb_forall with (x:=j) in All.
- unfold matches_testbit in All;rewrite N2Nat.id in All;apply Bool.eqb_prop;exact All.
- unfold bit_positions;cbn [List.In];lia.
Qed.
Theorem xor_byte_discriminator (x y:word 8) j:
j<8 -> (byte_test_word (N.lxor(w2n x)(w2n y)) j<>n2w 0 <->
byte_hit(w2n x)j<>byte_hit(w2n y)j).
Proof.
intro J;pose proof(w2n_lt x) as X;pose proof(w2n_lt y) as Y;change(dimword 8) with 256 in X,Y.
assert(Small:N.lxor(w2n x)(w2n y)<256).
{ destruct(decide(x=y)) as [->|D];[rewrite N.lxor_nilpotent;reflexivity|exact(proj2(byte_xor_range x y D))]. }
rewrite <-(bool_decide_spec (byte_test_word (N.lxor(w2n x)(w2n y)) j<>n2w 0));fold(byte_hit(N.lxor(w2n x)(w2n y))j).
rewrite !byte_hit_testbit by assumption;rewrite N.lxor_spec.
destruct(N.testbit(w2n x)(7-j)),(N.testbit(w2n y)(7-j));cbn;intuition congruence.
Qed.
End Qz54e.

Module Qz54f.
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
Import Qz54a.
Lemma returning_bit_is_set {F} (s t:state 64 F) x j v:
j<8 ->has_word s(strlit "x")(n2w x) ->has_word s(strlit "j")(n2w j) ->
evaluate(bit_body,s)=(Some(panSem.Return v),t) ->byte_test_word x j<>n2w 0.
Proof.
intros Bound X J Run.
let term:=eval cbv [bit_body first_loop diff_body scan_body guestFn_htab_first_diff panLang.body] in bit_body in change bit_body with term in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body] in Run.
fold (byte_bit_test(Var Local(strlit "x"))(Var Local(strlit "j"))) in Run;rewrite(byte_test_eval s x j Bound X J) in Run.
cbn [ValWord] in Run;destruct(bool_decide(byte_test_word x j=n2w 0)) eqn:Zero.
- apply bool_decide_spec in Zero;cbn [negb] in Run;rewrite(evaluate_eqn panLang.Skip) in Run;cbn [evaluate_body] in Run;
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- intro Bad;rewrite Bad in Zero;discriminate Zero.
Qed.
Lemma first_set_bit_result {F} (s t:state 64 F) x i j v:
j<=8 ->has_word s(strlit "x")(n2w x) -> has_word s (strlit "i") (n2w i) -> has_word s (strlit "j") (n2w j) ->
evaluate(While bit_guard bit_body,s)=(Some(panSem.Return v),t) -> exists b,j<=b<8 /\ v=ValWord(n2w(i*8+b)) /\ byte_test_word x b<>n2w 0 /\ forall k,j<=k<b ->byte_test_word x k=n2w 0.
Proof.
remember (clock s) as fuel;revert s Heqfuel j;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> j Bound X I J E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert (G:eval s bit_guard=Some(ValWord(if j<?8 then n2w 1 else n2w 0))).
{ cbn [bit_guard local_arg eval];rewrite J;cbn [ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by (change (dimword 64) with 18446744073709551616;lia).
change (INT_MIN 64) with 9223372036854775808;destruct (N.leb_spec 9223372036854775808 j);[lia|].
change (9223372036854775808<=?8) with false.
destruct (N.ltb_spec j 8), (Z.ltb_spec (Z.of_N j) (Z.of_N 8));try lia;reflexivity. }
rewrite G in E;destruct (N.ltb_spec j 8) as [Go|];[|discriminate E].
cbn [ValWord] in E;change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in E.
destruct (clock s=?0) eqn:Z;[discriminate E|apply N.eqb_neq in Z].
pose proof (counter_effect_sound (strlit "i") bit_body 0 eq_refl (dec_clock s) _ I) as Keep.
pose proof (counter_effect_sound (strlit "j") bit_body 1 eq_refl (dec_clock s) _ J) as Step.
pose proof(acts_keep (strlit "x") bit_body eq_refl (dec_clock s) _ X) as Xnext.
destruct (evaluate(bit_body,dec_clock s)) as [[r|] u] eqn:B;[destruct r|];try discriminate E;cbn [effect_post] in Keep,Step,Xnext;try contradiction.
- assert (v0=v) by congruence;subst v0;exists j;split;[lia|split;[exact(bit_body_return (dec_clock s) u i j v I J B)|split;[exact(returning_bit_is_set (dec_clock s) u x j v Go X J B)|intros;lia]]].
- pose proof(evaluate_clock _ _ _ _ B) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite (proj1 WORD_ADD_0) in Keep;rewrite word_add_n2w in Step;
destruct(IH (clock u) ltac:(lia) u eq_refl (j+1) ltac:(lia) Xnext Keep Step E) as (b & Bounds & Ret & Hit & Before).
exists b;split;[lia|split;[exact Ret|split;[exact Hit|]]];intros k Range;destruct(N.eq_dec k j) as [->|Dif];[exact(bit_body_fallthrough (dec_clock s) u x j None Go X J B)|apply Before;lia].
Qed.
End Qz54f.

Module Qz550.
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
Lemma diff_loaded_pair {F} (s:state 64 F) a b i val:
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "i")(n2w i) ->
eval s byte_diff=Some val ->exists x y,loaded_byte s(a+n2w i)%w=Some x /\loaded_byte s(b+n2w i)%w=Some y /\
val=ValWord(n2w(N.lxor(w2n x)(w2n y))).
Proof.
intros A B I V.
assert(Read:forall key addr,has_word s key addr ->
eval s(LoadByte(Op Add[Var Local key;Var Local(strlit "i")]))=
match loaded_byte s(addr+n2w i)%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end).
{ intros key addr K;cbn [eval extra.OPT_MMAP];rewrite K,I.
change(match loaded_byte s(addr+(n2w i+n2w 0))%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end=match loaded_byte s(addr+n2w i)%w with Some z=>Some(ValWord(w2w z:word 64))|None=>None end).
rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold byte_diff,probe,read_address,local_arg in V;cbn [eval extra.OPT_MMAP] in Read,V.
rewrite(Read _ _ A),(Read _ _ B) in V.
destruct(loaded_byte s(a+n2w i)%w) as [x|] eqn:X;destruct(loaded_byte s(b+n2w i)%w) as [y|] eqn:Y;try discriminate V.
exists x,y;split;[reflexivity|split;[reflexivity|]].
change(Some(ValWord(word_xor(w2w x:word 64)(word_xor(w2w y)(n2w 0))))=Some val) in V;injection V as <-.
unfold word_xor,w2w;rewrite !w2n_n2w;change(w2n(n2w 0:word 64)) with 0;rewrite N.lxor_0_r.
pose proof(w2n_lt x) as U;pose proof(w2n_lt y) as W;change(dimword 8) with 256 in U,W;change(dimword 64) with 18446744073709551616;repeat rewrite N.mod_small by lia;reflexivity.
Qed.
Lemma returning_byte_split {F} (s t:state 64 F) a b i v :
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s (strlit "i") (n2w i) -> evaluate(diff_body,s)=(Some(panSem.Return v),t) ->
exists x y j,loaded_byte s(a+n2w i)%w=Some x /\loaded_byte s(b+n2w i)%w=Some y /\j<8 /\
v=ValWord(n2w(i*8+j)) /\byte_hit(w2n x)j<>byte_hit(w2n y)j /\
forall k,k<j ->byte_hit(w2n x)k=byte_hit(w2n y)k.
Proof.
intros A Base I E;rewrite diff_structure in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (val & final & Read & Run & _).
destruct(diff_loaded_pair _ _ _ _ _ A Base I Read) as (x & y & X & Y & ->).
set (pre:=set_var (strlit "x") (ValWord(n2w(N.lxor(w2n x)(w2n y)))) s) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct (evaluate(If branch_guard bit_search panLang.Skip,pre)) as [[r|] u] eqn:B;
[injection Run as -> _|unfold advance_byte in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct (eval _ _) in Run;try discriminate Run;destruct (is_valid_value _ _ _ _) in Run;discriminate Run].
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;destruct (eval pre branch_guard) as [[[w]| | ]|] in B;try discriminate B.
destruct (negb _) in B;[|rewrite evaluate_eqn in B;discriminate B].
destruct (returned_decl _ _ _ _ _ _ _ B) as (zero & z & [= <-] & Loop & _).
lazymatch type of Loop with evaluate(_,?st)=_=>destruct(first_set_bit_result st z (N.lxor(w2n x)(w2n y)) i 0 v ltac:(lia)
ltac:(apply bind_other;[discriminate|apply bind_same]) ltac:(apply bind_other;[discriminate|apply bind_other;[discriminate|exact I]])
(bind_same _ _ _) Loop) as (j & Bounds & Ret & Hit & Earlier) end.
exists x,y,j;repeat split;try assumption;try lia.
- apply(proj1(xor_byte_discriminator x y j ltac:(lia)));exact Hit.
- intros k Small;destruct(decide(byte_hit(w2n x)k=byte_hit(w2n y)k)) as [Same|Diff];[exact Same|].
exfalso;apply(proj2(xor_byte_discriminator x y k ltac:(lia)) Diff);apply Earlier;lia.
Qed.
End Qz550.

Module Qz551.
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
Import Qz54a Qz50 Qz159 Qz3e.
Import Qz54b.
Import Qz54c.
Theorem strictly_different_bit {F} (s t:state 64 F) a b hit size ret:
code s=guest_table ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->hit<size ->byte_witness s a b hit ->
has_word s (strlit "key_len") (n2w size) -> size*8<dimword 64 ->
evaluate(function_body guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord d /\ w2n d<size*8.
Proof.
intros Code A B Hit Witness L Fit E;destruct (returned_decl _ _ _ _ _ _ _ E) as (zero & u & [= <-] & Body & _).
set (entry:=set_var (strlit "i") (ValWord(n2w 0)) s) in *.
assert (Cur:cursor entry (strlit "i") (strlit "key_len") 0 size) by
(unfold cursor,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
change (evaluate(Seq(While diff_guard diff_body) (panLang.Return(Panop Mul[Var Local(strlit "key_len");Const(n2w 8)])),entry)=(Some(panSem.Return ret),u)) in Body.
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate in Body.
destruct (evaluate(While diff_guard diff_body,entry)) as [[o|] v] eqn:Loop.
- injection Body as -> _;destruct (diff_loop_range entry v size 0 _ ltac:(lia) ltac:(lia) Cur Loop) as (index & Small & ->).
eexists;split;[reflexivity|rewrite w2n_n2w,N.mod_small by lia;lia].
- exfalso;eapply(different_byte_loop s entry v a b 0 hit size Code eq_refl Witness);[apply bind_other;[discriminate|exact A]|apply bind_other;[discriminate|exact B]|apply N.le_0_l|exact Hit|lia|exact Cur|exact Loop].
Qed.
Corollary first_diff_strict {F} (s t:state 64 F) a b hit size x y ret:
code s=guest_table ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s(strlit "key_len")(n2w size) ->
hit<size ->size*8<dimword 64 ->loaded_byte s(a+n2w hit)%w=Some x ->loaded_byte s(b+n2w hit)%w=Some y ->x<>y ->
evaluate(function_body guestFn_htab_first_diff,s)=(Some(panSem.Return ret),t) ->
exists d,ret=ValWord d /\w2n d<size*8.
Proof. intros C A B L Hit Fit X Y Diff Run;exact(strictly_different_bit _ _ _ _ _ _ _ C A B Hit (mismatching_loaded_bytes _ _ _ _ _ _ X Y Diff) L Fit Run). Qed.
End Qz551.

Module Qz552.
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
Lemma distinct_lane (a b:word 64):a<>b ->byte_align a=byte_align b ->w2n a mod 8<>w2n b mod 8.
Proof.
intros Diff Eq Off;apply Diff;apply word_eq_w2n;apply(f_equal w2n) in Eq;unfold byte_align in Eq;rewrite !w2n_align in Eq.
change(w2n a/8*8=w2n b/8*8) in Eq;pose proof(N.div_mod(w2n a)8 ltac:(discriminate));pose proof(N.div_mod(w2n b)8 ltac:(discriminate));lia.
Qed.
Theorem byte_copy_effect {F} (s t:state 64 F) dst src a b:
eval s dst=Some(ValWord a) ->eval s src=Some(ValWord b) ->
evaluate(StoreByte dst (LoadByte src),s)=(None,t) ->
exists w,loaded_byte s b=Some w /\loaded_byte t a=Some w /\
forall other,other<>a ->loaded_byte t other=loaded_byte s other.
Proof.
intros D S Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;rewrite D,S in Run;
cbn [ValWord] in Run;fold(loaded_byte s b) in Run;destruct(loaded_byte s b) as [w|] eqn:Read;[|discriminate Run].
unfold mem_store_byte in Run;destruct(memory s(byte_align a)) as [old] eqn:Old.
destruct(classical_dec(pred_set.IN (byte_align a)(memaddrs s))) as [Dom|];[|discriminate Run].
injection Run as <-;exists w;split;[reflexivity|].
assert(W:(w2w(w2w w:word 64):word 8)=w).
{ unfold w2w;rewrite w2n_n2w,N.mod_small;[apply n2w_w2n|pose proof(w2n_lt w) as W;change(dimword 8) with 256 in W;change(dimword 64) with 18446744073709551616;lia]. }
unfold loaded_byte,mem_load_byte;cbn [memory set_memory be memaddrs];rewrite W.
split.
- rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [|Bad];[|contradiction];destruct(classical_dec _) as [|Bad];[rewrite get_byte_set_byte by (change(8<=64);lia);reflexivity|contradiction].
- intros other Diff;rewrite combin.APPLY_UPDATE_THM;destruct(decide _) as [Same|];[|reflexivity];rewrite <-Same,Old.
destruct(classical_dec _);[rewrite get_byte_set_byte_irrelevant;[reflexivity|split;[change(16<=64);lia|apply distinct_lane;congruence]]|reflexivity].
Qed.
End Qz552.

Module Qz553.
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
Import Qz552.
Definition byte_offset (base:word 64)(j:N):=(base+n2w j)%w.
Definition copy_prefix {F} (initial now:state 64 F) dst src count:=
(forall j,j<count ->loaded_byte now(byte_offset dst j)=loaded_byte initial(byte_offset src j)) /\
(forall addr,(forall j,j<count ->addr<>byte_offset dst j) ->loaded_byte now addr=loaded_byte initial addr).
Lemma copy_prefix_empty {F} (s:state 64 F) dst src:copy_prefix s s dst src 0.
Proof. split;intros;[lia|reflexivity]. Qed.
Lemma byte_offset_value base j:w2n base+j<dimword 64 ->w2n(byte_offset base j)=w2n base+j.
Proof.
intro Fit;unfold byte_offset,word_add;rewrite !w2n_n2w;rewrite (N.mod_small j) by lia;apply N.mod_small;lia.
Qed.
Theorem advance_copy_prefix {F} (initial s t:state 64 F) dst src size i de se:
w2n dst+size<=dimword 64 ->w2n src+size<=dimword 64 ->
(w2n dst+size<=w2n src \/w2n src+size<=w2n dst) ->i<size ->copy_prefix initial s dst src i ->
eval s de=Some(ValWord(byte_offset dst i)) ->eval s se=Some(ValWord(byte_offset src i)) ->
evaluate(StoreByte de(LoadByte se),s)=(None,t) ->copy_prefix initial t dst src (i+1).
Proof.
intros D S Sep Small (Copied & Other) DE SE Run.
destruct(byte_copy_effect s t de se _ _ DE SE Run) as (w & Read & Write & Kept).
assert(Original:loaded_byte s(byte_offset src i)=loaded_byte initial(byte_offset src i)).
{ apply Other;intros j J E;apply(f_equal w2n) in E;rewrite !byte_offset_value in E by lia;lia. }
split.
- intros j J;destruct(N.eq_dec j i) as [->|Diff];[congruence|].
rewrite Kept;[apply Copied;lia|intro E;apply(f_equal w2n) in E;rewrite !byte_offset_value in E by lia;lia].
- intros addr Away;rewrite Kept;[apply Other;intros j J;apply Away;lia|apply Away;lia].
Qed.
End Qz553.

Module Qz554.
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
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Lemma insert_break_binding {F} (s t:state 64 F) key :
key<>strlit "b" -> evaluate(insert_body,s)=(Some panSem.Break,t) ->
FLOOKUP(locals t) key=FLOOKUP(locals s) key.
Proof.
intros Diff E.
let p:=eval cbv [insert_body insert_loop insert_path site function_body guestFn_htab_set panLang.body] in insert_body in change insert_body with p in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
lazymatch type of E with context[eval s ?e]=>destruct(eval s e) as [v|] end;try discriminate E.
destruct (bool_decide _) in E;try discriminate E.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set(inner:=st) in *;destruct(evaluate(Seq p q,inner)) as [r u] eqn:R in E end.
injection E as -> <-;rewrite evaluate_eqn in R;cbn [evaluate_body] in R;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in R;cbn [evaluate_body] in R.
lazymatch type of R with context[eval inner ?g]=>destruct(eval inner g) as [[[w]| | ]|] in R end;try discriminate R.
destruct(negb _) in R.
- rewrite (evaluate_eqn panLang.Break) in R;injection R as <-.
change (FLOOKUP (res_var (locals inner) (strlit "b",FLOOKUP (locals s) (strlit "b"))) key=FLOOKUP (locals s) key).
rewrite FLOOKUP_pan_res_var_thm;unfold inner;cbn [set_locals locals];rewrite FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- rewrite (evaluate_eqn panLang.Skip) in R;cbn [evaluate_body] in R.
exfalso;lazymatch type of R with evaluate(?q,_)=_=>exact(falls_through_sound q eq_refl _ _ _ R) end.
Qed.

Definition walk_positions {F} (s:state 64 F) (live:word 64->Prop) := exists i p,
has_word s (strlit "n") i /\ live i /\ has_word s (strlit "p") p /\ (p=n2w 0 \/ live p).

Theorem insertion_walk_positions {F} (s t:state 64 F) nodes bits live tag d :
ordered_nodes s nodes bits live tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "d") d -> w2n d<=w2n bits -> walk_positions s live ->
evaluate(insert_loop,s)=(None,t) -> walk_positions t live.
Proof.
remember(clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using (well_founded_induction N.lt_wf_0).
intros s -> O B D Cut (i & p & I & Live & P & Parent) Run;rewrite insert_shape,evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s (cursor_guard (strlit "n"))) as [[[w]| | ]|] in Run;try discriminate Run.
destruct(negb _) in Run;[|injection Run as <-;exists i,p;auto].
destruct(clock s=?0) eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(insert_body,dec_clock s)) as [res u] eqn:E in Run.
assert (Repeat:repeats_loop res=true -> walk_positions u live /\ ordered_nodes u nodes bits live tag /\ has_word u (strlit "nodes") nodes /\ has_word u (strlit "d") d).
{ intro Rep;destruct(O _ Live) as (Tag & Width & Edges).
destruct(decide(tag i=bits)) as [Eq|Ne].
- exfalso;destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) i i res B I D Tag ltac:(rewrite Eq;lia) E Rep) as (Lt & _);rewrite Eq in Lt;lia.
- destruct(Edges Ne) as (l & h & L & H & VL & VH & _).
destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) l h res B I D Tag ltac:(auto) E Rep) as (_ & [->| ->]).
all:split;[lazymatch goal with |-walk_positions (set_var _ (ValWord ?child) _) _ =>exists child,i end;
split;[apply bind_same|split;[assumption|split;[apply bind_other;[discriminate|apply bind_same]|auto]]]|].
all:split;[exact O|split];repeat (apply bind_other;[discriminate|]);assumption. }
assert (Step:clock u<clock s) by (pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [dec_clock set_clock clock] in Cl;lia).
destruct res as [r|];[destruct r|];try discriminate Run.
all:try (destruct(Repeat eq_refl) as (Positions & Ou & Bu & Du);exact(IH _ Step u eq_refl Ou Bu Du Cut Positions Run)).
injection Run as <-;exists i,p;split;[|split;[exact Live|split;[|exact Parent]]].
- unfold has_word;rewrite (insert_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I.
- unfold has_word;rewrite (insert_break_binding _ _ (strlit "p") ltac:(discriminate) E);exact P.
Qed.

Import Qz187 Qz179 Qz49 Qz8c Qz50.
End Qz554.

Module Qz555.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz17f.
Import Qz185.
Lemma heap_bind_frames {F} k e q (s t:state 64 F) p bytes ret:
code s=guest_table -> heap_ptr_at s p -> w2n p<=w2n heap_limit -> eval s e=Some(ValWord bytes) ->
evaluate(DecCall k One (strlit "alloc") [e] q,s)=(Some(panSem.Return ret),t) ->
exists (entry final:state 64 F) next,locals entry=locals s |+ (k,ValWord p) /\ memory entry=memory s /\
code entry=guest_table /\ heap_ptr_at entry next /\ w2n p+w2n bytes<=w2n next /\ w2n next<=w2n heap_limit /\
evaluate(q,entry)=(Some(panSem.Return ret),final) /\ memory final=memory t /\ globals final=globals t.
Proof.
intros C Hp Fit V E;destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & val & z & final & A & L & Alloc & Tail & ->).
cbn [extra.OPT_MMAP] in A;rewrite V in A;injection A as <-.
unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct (heap_alloc_return st z bytes val C ltac:(reflexivity) Alloc)
as (base & Start & Room & Lim & -> & Mem & G) end.
change (heap_ptr_at s base) in Start;unfold heap_ptr_at in Start,Hp;rewrite Hp in Start;injection Start as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,final,(heap_next p bytes) end.
repeat split;try reflexivity;try assumption.
- exact(eq_trans (evaluate_code_invariant _ _ _ _ Alloc) C).
- unfold heap_ptr_at;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Room Fit).
Qed.
Lemma relocation_frames {F} key off width q cap stride d (s t:state 64 F) tab heap ret:
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,growth_locals s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
growth_stage_entry s tab heap cap stride ->
evaluate(grow_stage key off width q,s)=(Some(panSem.Return ret),t) ->
exists next (w fin:state 64 F), growth_stage_entry w tab next cap stride /\ w2n heap+(2*cap+1)*d<=w2n next /\
gas_cell w tab off=panSem.Word heap /\ (forall field,field+8<=88 -> field<>off -> gas_cell w tab field=gas_cell s tab field) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t /\ globals fin=globals t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small (Code & T & Loc & N & Hp & Below & Limit) E.
destruct (heap_bind_frames key _ _ s t heap _ ret Code Hp Limit (growth_amount_named _ _ _ _ _ N (Width _ Loc)) E)
as (u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert (U:has_word u (strlit "t") tab /\ growth_locals u cap stride /\ has_word u (strlit "ncap") (n2w(2*cap)) /\ has_word u key heap).
{ destruct Loc as (Old & Str);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct (decide P) end;congruence. }
destruct U as (Tu & Locu & Nu & Dest).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large) in Space.
assert (Room:w2n heap+(cap+1)*d<=dimword 64) by (pose proof(w2n_lt next);nia).
destruct (copy_call_range u v (Var Local key) (table_arg off) _ heap ((cap+1)*d) Cu Dest (grow_amount_eval _ _ _ _ (proj1 Locu) (Width _ Locu)) Small Room Copy) as (Lv & Outside).
assert (Gv:globals v=globals u) by exact(globals_check_sound _ copy_globals_env (copy_call _ _ _) eq_refl u v _ Cu Copy).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv;exact Tu).
assert (Dv:has_word v key heap) by (unfold has_word;rewrite Lv;exact Dest).
destruct (return_after_store _ _ _ _ _ _ Tail) as (w & Put & End).
destruct (stored_word _ _ _ (Var Local key) _ _ (increment_eval v _ _ (n2w off) Tv) Dv Put) as (_ & Slot & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lw & Gw).
assert (Tw:has_word w (strlit "t") tab) by (unfold has_word;rewrite Lw;exact Tv).
assert (Locw:growth_locals w cap stride) by (unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu).
assert (Nw:has_word w (strlit "ncap") (n2w(2*cap))) by (unfold has_word;rewrite Lw,Lv;exact Nu).
assert (Hw:heap_ptr_at w next) by (unfold heap_ptr_at;rewrite Gw,Gv;exact Hu).
assert (Cw:code w=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold growth_stage_entry;repeat first [assumption|solve [lia]|split]|].
split;[exact Space|split;[exact Slot|split;[|auto]]].
intros field Range Different;unfold gas_cell;rewrite Other,Outside,Mu;[reflexivity|left;rewrite frame_slot_offset by (pose proof(w2n_lt heap);lia);lia|].
intro Eq;apply offset_equal in Eq;[lia|change (field<18446744073709551616);lia|change (off<18446744073709551616);lia].
Qed.
Lemma relocated_stages_heap {F} (s t:state 64 F) tab heap cap stride ret:
growth_stage_entry s tab heap cap stride -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
(relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24) /\
exists stop,heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit.
Proof.
intros Entry Fit Large E;unfold grow_arrays in E.
pose proof Entry as (_ & _ & _ & _ & _ & Low & _).
destruct (relocation_frames (strlit "keys") 32 (Var Local(strlit "stride")) _ cap stride stride s t tab heap ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>proj2 Loc) (Large stride ltac:(auto)) (Fit stride ltac:(auto)) Entry E)
as (nodes & w & fin & Ew & KeyRoom & Key & KeepK & Run & Result & G1).
destruct (relocation_frames (strlit "nodes") 40 (Const(n2w 32)) _ cap stride 32 w fin tab nodes ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>eq_refl) (Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) Ew Run)
as (order & x & z & Ex & NodeRoom & Node & KeepN & Run2 & Result2 & G2).
destruct (relocation_frames (strlit "order") 48 (Const(n2w 8)) _ cap stride 8 x z tab order ret ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia)
(fun u Loc=>eq_refl) (Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) Ex Run2)
as (stop & y & last & (Cy & Ty & Loy & Ny & Hp & Ly & Limit) & OrderRoom & Ord & KeepO & Run3 & Result3 & G3).
assert (Last:forall f,f=24 \/ f=32 \/ f=40 \/ f=48 -> gas_cell t tab f=gas_cell y tab f).
{ intros f Cases;pose proof(growth_finish_header cap stride f ltac:(lia) ltac:(lia) y last tab stop ret Cy Ty Loy Ny Hp Ly Limit Run3) as H.
unfold growth_header_post,gas_cell in *;rewrite <-Result,<-Result2,<-Result3,H;destruct (N.eqb_spec f 80);[lia|reflexivity]. }
assert (Heap:exists stop,heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit).
{ exists stop;split;[|auto]. unfold heap_ptr_at in *;rewrite <-G1,<-G2,<-G3.
rewrite (globals_check_sound _ copy_globals_env grow_finish eq_refl y last _ Cy Run3);exact Hp. }
split;[|exact Heap]. split;[exists nodes,order;split;[unfold array_ranges;lia|]|].
- split;[exact Low|split;[exact KeyRoom|]].
rewrite (Last 32 ltac:(auto)),KeepO,KeepN by lia;rewrite (Last 40 ltac:(auto)),KeepO by lia;rewrite (Last 48 ltac:(auto));auto.
- rewrite (Last 24 ltac:(auto)),KeepO,KeepN,KeepK by lia;reflexivity.
Qed.
Theorem grow_relocation_heap {F} (s t:state 64 F) tab heap cap stride ret:
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> (relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24) /\
exists stop,heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit.
Proof.
intros Code T Hp Low Lim D C Ds S Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (old & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (relocated_stages_heap st last tab heap cap stride ret);[|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz555.

Module Qz556.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz555.
Lemma grow_call_heap {F} (s t:state 64 F) tab heap cap stride:
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(grow_call,s)=(None,t) -> (relocated_arrays t tab heap cap stride /\ gas_cell t tab 24=gas_cell s tab 24) /\
exists stop,heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit.
Proof.
intros C T (Hp & D & Cap & Ds & S) Low Lim Fit Large E;unfold grow_call in E.
rewrite evaluate_eqn in E;cbn [evaluate_body extra.OPT_MMAP eval] in E;rewrite T in E;cbn [option.OPTION_BIND Basics.compose] in E.
assert (Fn:FLOOKUP guest_table (strlit "htab_grow")=Some([(strlit "t",One)],(function_body guestFn_htab_grow,One))) by (vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E;destruct (_ && _)%bool in E;try discriminate E.
destruct (clock s=?0) in E;try discriminate E;rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(_,?st)]=>set (entry:=st) in * end.
destruct (evaluate(function_body guestFn_htab_grow,entry)) as [[r|] u] eqn:R;[destruct r|];try discriminate E.
destruct (negb _) in E;try discriminate E;injection E as <-.
exact(grow_relocation_heap entry u tab heap cap stride _ C ltac:(reflexivity) Hp Low Lim D Cap Ds S Fit Large R).
Qed.
Lemma grow_call_layout_heap {F} (s t:state 64 F) tab heap size stride pos cap :
code s=guest_table -> has_word s (strlit "t") tab -> growth_header s tab heap cap stride ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> growth_fits cap stride -> allocated_growth_fits cap stride ->
growth_leaf_slots s tab size pos -> w2n pos<=2*cap -> size<=stride ->
evaluate(grow_call,s)=(None,t) ->
exists nodes order stop,insertion_table_layout t tab heap nodes order pos size stride (2*cap) /\
heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit.
Proof.
intros Code T Head Low Lim Fit Large ((Dl & Len) & (Dp & Pos) & Dom) P Width Run.
destruct(grow_call_heap s t tab heap cap stride Code T Head Low Lim Fit Large Run) as
(((nodes & order & Ranges & Start & Room & K & N & O) & Count) & stop & Hstop).
pose proof (grow_call_length _ _ _ _ _ _ Code T Head Low Lim Fit Large Run) as L.
pose proof (grow_call_header _ _ _ _ _ _ 8 ltac:(auto) Code T Head Low Lim Fit Large Run) as Str.
pose proof (proj1(evaluate_invariants _ _ _ _ Run)) as Dt.
destruct Head as (_ & _ & _ & Ds & S);change (gas_cell t tab 8=gas_cell s tab 8) in Str.
exists nodes,order,stop;split;[|exact Hstop].
unfold insertion_table_layout,leaf_table_slot;repeat first [assumption|solve [rewrite Dt;apply Dom;auto]|solve [rewrite Dt;assumption]|solve [congruence]|split].
Qed.
Theorem grown_node_table_layout {F} (s t:state 64 F) tab heap idx size stride pos cap ret:
code s=guest_table -> has_word s (strlit "t") tab -> node_header s tab (n2w 0) idx cap stride ->
heap_ptr_at s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit -> cap<dimword 64 ->
growth_fits cap stride -> allocated_growth_fits cap stride -> growth_leaf_slots s tab size pos ->
cap<w2n idx<=2*cap -> w2n pos<=2*cap -> size<=stride -> size+32<dimword 64 ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists nodes order stop,insertion_table_layout t tab heap nodes order pos size stride (2*cap) /\
heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit.
Proof.
intros Code T Head Hp Low Lim Small Fit Large Slots (Grow & Ix) P Width Size Run.
destruct (Head _ _ (or_introl eq_refl)) as (Df & F0).
destruct (Head _ _ (or_intror(or_introl eq_refl))) as (Dn & Nv).
rewrite new_node_shape in Run;destruct (returned_decl _ _ _ _ _ _ _ Run) as (f & last & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T Df F0) in Read;injection Read as <-.
set (one:=set_var (strlit "f") (ValWord(n2w 0)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (G:eval one free_node_test=Some(ValWord(n2w 0))) by (unfold one;cbn [free_node_test eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply (skipped_guard _ _ _ _ _ _ G) in Body.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (n & finish & Read & Tail & ->).
change (eval one (table_arg 64)=Some n) in Read;rewrite (header_read_at _ _ _ _ T1 Dn Nv) in Read;injection Read as <-.
set (two:=set_var (strlit "next") (ValWord idx) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
destruct (seq_return_after _ _ _ _ _ (fun a b r R=>Qz131.falls_through_sound (If grow_node_test grow_call panLang.Skip) eq_refl a b _ R) Tail) as (u & Guard & End).

destruct (Head 80 _ (or_intror(or_intror(or_introl eq_refl)))) as (Dc & C).
destruct (Head 8 _ (or_intror(or_intror(or_intror eq_refl)))) as (Ds & S).
assert (H:growth_header two tab heap cap stride) by (unfold growth_header;auto).
assert (Test:eval two grow_node_test=Some(ValWord(n2w 1))).
{ unfold grow_node_test;cbn [eval];rewrite (header_read_at two tab 80 _ T2 Dc C).
assert (I:has_word two (strlit "next") idx) by apply bind_same;rewrite I;cbn [ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Small.
destruct (N.ltb_spec cap (w2n idx));[reflexivity|lia]. }
rewrite evaluate_eqn in Guard;cbn [evaluate_body] in Guard;rewrite Test in Guard;change (evaluate(grow_call,two)=(None,u)) in Guard.
destruct(grow_call_layout_heap two u tab heap size stride pos cap Code T2 H Low Lim Fit Large Slots P Width Guard) as
(nodes & order & stop & Layout & Hstop & Lstop & Limit).
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite (proj1(discard_done _ _ _ _ Guard));exact T2).
assert(Cu:code u=guest_table) by exact(eq_trans (evaluate_code_invariant _ _ _ _ Guard) (Code:code two=guest_table)).
assert(Gl:globals finish=globals u) by exact(globals_check_sound _ copy_globals_env node_finish eq_refl u finish _ Cu End).
exists nodes,order,stop;split;[|split;[change(heap_ptr_at finish stop);unfold heap_ptr_at;rewrite Gl;exact Hstop|auto]].
pose proof Layout as (Ranges & Start & Room & Bound & W & Len & Str & K & N & Pos & O).
assert(Keep:forall f w,f<64 -> leaf_table_slot u tab f w -> leaf_table_slot finish tab f w).
{ intros f w B [Dom Old];split;[rewrite (proj1(evaluate_invariants _ _ _ _ End));exact Dom|rewrite(node_finish_keeps u finish tab ret f B Tu End);exact Old]. }
change(insertion_table_layout finish tab heap nodes order pos size stride (2*cap)).
unfold insertion_table_layout;repeat first [assumption|solve[eapply Keep;[lia|assumption]]|split].
Qed.
End Qz556.

Module Qz557.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526 Qz556.
Theorem growing_leaf_layout {F} (s t:state 64 F) tab heap next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> heap_ptr_at s heap -> w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
2<=cap -> cap<w2n next<=cap+1 -> insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
exists ns ord stop,ret=ValWord next /\ heap_ptr_at t stop /\ w2n tab+88<=w2n stop /\ w2n stop<=w2n heap_limit /\
node_header t tab (n2w 0) (next+n2w 1)%w (2*cap) stride /\
insertion_table_layout t tab heap ns ord (pos+n2w 1)%w size stride (2*cap).
Proof.
intros M T V Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as (Ranges & KeyLow & Room & P & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.


assert (Fit:growth_fits cap stride /\ allocated_growth_fits cap stride).
{ unfold growth_fits,allocated_growth_fits;split;intros d [->|[->| ->]];change (dimword 64) with 18446744073709551616;nia. }
destruct Fit as [Fit Large].
assert(Slots:growth_leaf_slots entry tab size pos) by (split;[exact Len|split;[exact Count|intros f [->|[->| ->]];first [exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(grown_node_table_layout entry z tab heap next size stride pos cap id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia)
Fit Large Slots ltac:(lia) ltac:(lia) Width ltac:(lia) Node) as (ns & ord & stop & Lz & Hz & Bz & Limit).
destruct(unused_allocation_header entry z tab heap next cap stride id (proj1 M) eq_refl Head Hp Low Lim ltac:(lia) Fit Large Node) as (-> & Header).
unfold next_capacity in Header;destruct(N.ltb_spec cap (w2n next));[|lia].
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).

destruct(finish_leaf_layout pre fin tab next (n2w 0) (next+n2w 1)%w size stride heap ns ord pos (2*cap) value ret
Cp Tp (bind_same _ _ _) Vp Header Lz ltac:(lia) ltac:(lia) Tail) as (Id & Gl & Hf & Lf).
exists ns,ord,stop;split;[exact Id|split;[change(heap_ptr_at fin stop);unfold heap_ptr_at;rewrite Gl;exact Hz|auto]].
Qed.
End Qz557.

Module Qz558.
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
Import Qz54a Qz50 Qz159 Qz3e.
Import Qz54b.
Import Qz54c.
Import alignment byte.
Definition different_keys {F} (s:state 64 F) (a b:word 64) size :=
exists i x y,i<size /\ loaded_byte s(a+n2w i)%w=Some x /\loaded_byte s(b+n2w i)%w=Some y /\x<>y.
Lemma aligned_byte_read {F} (s:state 64 F) p w j:
aligned 3 p ->memaddrs s p ->memory s p=Word w ->j<8 ->
loaded_byte s(p+n2w j)%w=Some(get_byte(n2w j)w(be s)).
Proof.
intros Align Dom Cell J.
assert(A:byte_align(p+n2w j)%w=p).
{ apply(align_add_aligned 3);split;[exact Align|rewrite w2n_n2w,N.mod_small;[exact J|change(j<18446744073709551616);lia]]. }
apply aligned_iff in Align;change(w2n p mod 8=0) in Align.
assert(L:w2n(p+n2w j)%w mod 8=j).
{ unfold word_add;rewrite !w2n_n2w;change(dimword 64) with 18446744073709551616.
pose proof(w2n_lt p) as Fit;change(w2n p<18446744073709551616) in Fit.
rewrite (N.mod_small j) by lia;rewrite(N.mod_small (w2n p+j)) by lia;rewrite N.Div0.add_mod,Align,N.add_0_l,!N.mod_small by lia;reflexivity. }
unfold loaded_byte,mem_load_byte;rewrite A,Cell;destruct(classical_dec _);[|contradiction].
f_equal;rewrite <-(get_byte_cycle (p+n2w j)%w _ _ ltac:(change(8<=64);lia));change(dimindex 64/8) with 8;rewrite L;reflexivity.
Qed.
Theorem different_aligned_words {F} (s:state 64 F) a b off size x y:
let p:=(a+n2w off)%w in let q:=(b+n2w off)%w in
off+8<=size ->aligned 3 p ->aligned 3 q ->memaddrs s p ->memaddrs s q ->
memory s p=Word x ->memory s q=Word y ->x<>y ->different_keys s a b size.
Proof.
intros p q Room AP AQ DP DQ X Y Diff.
assert(W:exists j,j<8 /\get_byte(n2w j)x(be s)<>get_byte(n2w j)y(be s)).
{ apply NNPP;intro None;apply Diff;apply(word_eq_of_get_byte _ _ (be s));[split;[change(8<=64);lia|exists 8;reflexivity]|].
intros j B;apply NNPP;intros Neq;apply None;exists j;auto. }
destruct W as (j & Small & Ne);exists(off+j),(get_byte(n2w j)x(be s)),(get_byte(n2w j)y(be s));rewrite <-word_add_n2w,!WORD_ADD_ASSOC;fold p q.
split;[lia|split;[exact(aligned_byte_read _ _ _ _ AP DP X Small)|split;[exact(aligned_byte_read _ _ _ _ AQ DQ Y Small)|exact Ne]]].
Qed.
End Qz558.

Module Qz559.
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
Import Qz54a Qz50 Qz159 Qz3e.
Import Qz54b.
Import Qz54c.
Import alignment byte.
Import Qz558.

Import SourceSemantics Parameters.
Lemma mapped_word_aligned w:ordinaryDomain w ->aligned 3 w.
Proof.
unfold ordinaryDomain;intros D;apply pan_globalsProof.in_addresses in D as (i & E & Bound).
change(i<3888119741) in Bound;change(w=(n2w sourceBase+n2w i*n2w 8)%w) in E.
apply aligned_iff;rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w.
change(((2701131776+i*8) mod 18446744073709551616) mod 8=0).
rewrite (N.mod_small (2701131776+i*8)) by lia;lia.
Qed.

Definition comparison_load (single:bool)(a:exp 64):=if single then LoadByte a else panLang.Load One a.
Lemma compared_load_mismatch {F} (s:state 64 F) a b size off (single:bool) lhs rhs x y:
memaddrs s=ordinaryDomain ->off+(if single then 1 else 8)<=size ->
eval s lhs=Some(ValWord(a+n2w off)%w) ->eval s rhs=Some(ValWord(b+n2w off)%w) ->
eval s(comparison_load single lhs)=Some(ValWord x) ->eval s(comparison_load single rhs)=Some(ValWord y) ->
x<>y ->different_keys s a b size.
Proof.
intros Dom Room A B X Y Neq;destruct single;cbn [comparison_load eval] in X,Y;rewrite A in X;rewrite B in Y.
- cbn [ValWord] in X,Y;fold(loaded_byte s(a+n2w off)%w) in X;fold(loaded_byte s(b+n2w off)%w) in Y.
destruct(loaded_byte s(a+n2w off)%w) as [u|] eqn:U;[|discriminate X].
destruct(loaded_byte s(b+n2w off)%w) as [v|] eqn:V;[|discriminate Y].
exists off,u,v;split;[lia|split;[exact U|split;[exact V|]]];intros ->;apply Neq;injection X as <-;injection Y as <-;reflexivity.
- cbn [ValWord mem_load mem_load_f is_wf_shape] in X,Y.
destruct(classical_dec _) as [DA|] in X;[|discriminate X];destruct(classical_dec _) as [DB|] in Y;[|discriminate Y].
assert(C:memory s(a+n2w off)%w=Word x) by (destruct(memory s(a+n2w off)%w);injection X as <-;reflexivity);assert(D:memory s(b+n2w off)%w=Word y) by (destruct(memory s(b+n2w off)%w);injection Y as <-;reflexivity).
exact(different_aligned_words _ _ _ _ _ _ _ Room (mapped_word_aligned _ (eq_ind _ (fun f=>f (a+n2w off)%w) DA _ Dom))
(mapped_word_aligned _ (eq_ind _ (fun f=>f (b+n2w off)%w) DB _ Dom)) DA DB C D Neq).
Qed.
End Qz559.

Module Qz55a.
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
Import Qz54a Qz50 Qz159 Qz3e.
Import Qz54b.
Import Qz54c.
Import alignment byte.
Import Qz558.

Import SourceSemantics Parameters.
Import Qz559.
Definition reject_if_unequal (x y:exp 64):prog 64:=
If(Cmp NotEqual x y)(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Lemma mismatch_or_tail {F} x y q (s t:state 64 F):
evaluate(Seq(reject_if_unequal x y)q,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
(exists a b,eval s x=Some(ValWord a) /\eval s y=Some(ValWord b) /\a<>b) \/
evaluate(q,s)=(Some(panSem.Return(ValWord(n2w 0))),t).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(reject_if_unequal _ _)) in Run;
cbn [reject_if_unequal evaluate_body eval] in Run.
destruct(eval s x) as [[[a]| | ]|] eqn:X, (eval s y) as [[[b]| | ]|] eqn:Y;try discriminate Run.
cbn [ValWord word_cmp] in Run;destruct(bool_decide(a=b)) eqn:Eq.
- right;change(evaluate(q,s)=(Some(panSem.Return(ValWord(n2w 0))),t)) in Run;exact Run.
- left;exists a,b;repeat split;intro Same;apply(proj2(bool_decide_spec _)) in Same;congruence.
Qed.
Definition fixed_key_address k off:=if off=?0 then Var Local k else Qz1.increment k(n2w off).
Lemma fixed_key_address_eval {F} (s:state 64 F) k a off:has_word s k a ->
eval s(fixed_key_address k off)=Some(ValWord(a+n2w off)%w).
Proof.
intros A;unfold fixed_key_address;destruct(N.eqb_spec off 0) as [->|D];[rewrite(proj1 WORD_ADD_0);exact A|apply increment_eval,A].
Qed.
Fixpoint fixed_comparisons (rows:list(bool*N)):prog 64:=
match rows with []=>panLang.Return(panLang.Const(n2w 1))|(single,off)::tl=>
Seq(reject_if_unequal(comparison_load single(fixed_key_address(strlit "a")off))
(comparison_load single(fixed_key_address(strlit "b")off)))(fixed_comparisons tl) end.
Definition rows_fit size rows:=forall (single:bool) off,List.In(single,off)rows ->off+(if single then 1 else 8)<=size.
Theorem fixed_comparisons_reject {F} rows (s t:state 64 F) a b size:
rows_fit size rows ->memaddrs s=ordinaryDomain ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->
evaluate(fixed_comparisons rows,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
induction rows as [|[single off] tl IH];intros Fit Dom A B Run.
- cbn [fixed_comparisons] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run.
- destruct(mismatch_or_tail _ _ _ _ _ Run) as [(x & y & X & Y & Ne)|Next].
+ exact(compared_load_mismatch _ _ _ _ _ _ _ _ _ _ Dom (Fit _ _ (or_introl eq_refl))
(fixed_key_address_eval s _ a off A)(fixed_key_address_eval s _ b off B) X Y Ne).
+ apply IH;try assumption;intros k idx In;exact(Fit k idx (or_intror In)).
Qed.
End Qz55a.

Module Qz55b.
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
Import Qz54a Qz50 Qz159 Qz3e.
Import Qz54b.
Import Qz54c.
Import alignment byte.
Import Qz558.

Import SourceSemantics Parameters.
Import Qz559.
Import Qz55a Qz164.
Definition account_checks:list(bool*N):=[(false,0);(false,8);(true,16);(true,17);(true,18);(true,19)].
Definition storage_checks:list(bool*N):=[(false,0);(false,8);(false,16);(false,24);(false,32);(false,40);(true,48);(true,49);(true,50);(true,51)].
Definition size_guard size:=Cmp Equal(Var Local(strlit "n"))(panLang.Const(n2w size)):exp 64.
Example account_comparison_shape:cmp20=If(size_guard 20)(fixed_comparisons account_checks)panLang.Skip.
Proof. reflexivity. Qed.
Example storage_comparison_shape:cmp52=If(size_guard 52)(fixed_comparisons storage_checks)panLang.Skip.
Proof. reflexivity. Qed.
Lemma fixed_comparisons_exit {F} rows(s t:state 64 F):evaluate(fixed_comparisons rows,s)<>(None,t).
Proof.
induction rows as [|[single off] tl IH];cbn [fixed_comparisons];intro Run.
- rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run.
- rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(reject_if_unequal _ _)) in Run;cbn [evaluate_body reject_if_unequal] in Run.
destruct(eval s _) as [[[w]| | ]|];try discriminate Run;destruct(negb _).
+ rewrite(evaluate_eqn(panLang.Return _)) in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run.
+ exact(IH Run).
Qed.
Lemma exit_ignores_tail {F} p q(s:state 64 F):
(forall t,evaluate(p,s)<>(None,t)) ->evaluate(Seq p q,s)=evaluate(p,s).
Proof.
intros Done;rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate;
destruct(evaluate(p,s)) as [[r|] u] eqn:E;[reflexivity|contradiction(Done u eq_refl)].
Qed.
Lemma if_one {F} g p q(s:state 64 F):eval s g=Some(ValWord(n2w 1)) ->evaluate(If g p q,s)=evaluate(p,s).
Proof. intro E;rewrite(evaluate_eqn(If _ _ _));cbn [evaluate_body];rewrite E;reflexivity. Qed.
Lemma if_zero {F} g p q(s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(If g p q,s)=evaluate(q,s).
Proof. intro E;rewrite(evaluate_eqn(If _ _ _));cbn [evaluate_body];rewrite E;reflexivity. Qed.
Lemma seq_from_left {F} p q (s:state 64 F) v:
evaluate(p,s)=v ->(forall t,v<>(None,t)) ->evaluate(Seq p q,s)=v.
Proof. intros E Exit;rewrite exit_ignores_tail;[exact E|rewrite E;exact Exit]. Qed.
Lemma seq_from_skip {F} p q(s:state 64 F):evaluate(p,s)=(None,s) ->evaluate(Seq p q,s)=evaluate(q,s).
Proof. intros E;rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,E;reflexivity. Qed.
Lemma size_check {F} (s:state 64 F) w k:has_word s(strlit "n")w ->
eval s(size_guard k)=Some(ValWord(if bool_decide(w=n2w k) then n2w 1 else n2w 0)).
Proof. intros N;cbn [size_guard eval];rewrite N;reflexivity. Qed.
Definition aligned_comparisons:=Seq cmp20(Seq cmp32(Seq cmp52
(Seq(chunk ci cn 32(wide_block cmp_parts))(chunk ci cn 8(word_block cmp_parts))))).
Lemma aligned_account_arm {F} (s:state 64 F):has_word s(strlit "n")(n2w 20) ->
evaluate(aligned_comparisons,s)=evaluate(fixed_comparisons account_checks,s).
Proof.
intro N;unfold aligned_comparisons;rewrite account_comparison_shape;apply seq_from_left;[apply if_one;rewrite(size_check _ _ _ N);reflexivity|apply fixed_comparisons_exit].
Qed.
Lemma aligned_storage_arm {F} (s:state 64 F):has_word s(strlit "n")(n2w 52) ->
evaluate(aligned_comparisons,s)=evaluate(fixed_comparisons storage_checks,s).
Proof.
intro N;unfold aligned_comparisons;rewrite account_comparison_shape;rewrite seq_from_skip by(rewrite if_zero;[rewrite (evaluate_eqn panLang.Skip);reflexivity|rewrite(size_check _ _ _ N);reflexivity]).
change cmp32 with (If(size_guard 32)(match cmp32 with If _ p _=>p|_=>panLang.Skip end)panLang.Skip).
rewrite seq_from_skip by(rewrite if_zero;[rewrite (evaluate_eqn panLang.Skip);reflexivity|rewrite(size_check _ _ _ N);reflexivity]).
rewrite storage_comparison_shape;apply seq_from_left;[apply if_one;rewrite(size_check _ _ _ N);reflexivity|apply fixed_comparisons_exit].
Qed.
End Qz55b.

Module Qz55c.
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
Import Qz54a Qz50 Qz159 Qz3e.
Import Qz54b.
Import Qz54c.
Import alignment byte.
Import Qz558.

Import SourceSemantics Parameters.
Import Qz559.
Import Qz55a Qz164.
Import Qz55b.
Definition indexed_key_address k off:exp 64:=Op Add
(if off=?0 then [Var Local k;Var Local ci] else [Var Local k;Var Local ci;panLang.Const(n2w off)]).
Lemma indexed_key_eval {F} (s:state 64 F) k a i off:has_word s k a ->has_word s ci(n2w i) ->
eval s(indexed_key_address k off)=Some(ValWord(a+n2w(i+off))%w).
Proof.
intros A I;unfold indexed_key_address;destruct(N.eqb_spec off 0) as [->|NZ];cbn [eval extra.OPT_MMAP];rewrite A,I.
- change(Some(ValWord(a+(n2w i+n2w 0))%w)=Some(ValWord(a+n2w(i+0))%w));rewrite(proj1 WORD_ADD_0),N.add_0_r;reflexivity.
- change(Some(ValWord(a+(n2w i+(n2w off+n2w 0)))%w)=Some(ValWord(a+n2w(i+off))%w));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity.
Qed.
Fixpoint streaming_checks (offs:list N) (d:N):prog 64:=
match offs with []=>Assign Local ci (Qz1.increment ci(n2w d))
|off::tl=>Seq(reject_if_unequal(LoadByte(indexed_key_address(strlit "a")off))
(LoadByte(indexed_key_address(strlit "b")off)))(streaming_checks tl d) end.
Definition byte_group:list N:=[0;1;2;3;4;5;6;7].




Lemma streaming_rejection {F} offs (s t:state 64 F) a b d i size:
(forall off,List.In off offs ->off<d) ->i+d<=size ->memaddrs s=ordinaryDomain ->
has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s ci(n2w i) ->
evaluate(streaming_checks offs d,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
induction offs as [|off tl IH];intros Fit Room Dom A B I Run.
- cbn [streaming_checks] in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;destruct(eval _ _) in Run;[destruct(is_valid_value _ _ _ _) in Run|];discriminate Run.
- destruct(mismatch_or_tail _ _ _ _ _ Run) as [(x & y & X & Y & Ne)|Next].
+ assert(O:off<d) by(apply Fit;left;reflexivity).
exact(compared_load_mismatch s a b size (i+off) true _ _ x y Dom ltac:(change(i+off+1<=size);lia)
(indexed_key_eval _ _ _ _ _ A I)(indexed_key_eval _ _ _ _ _ B I) X Y Ne).
+ apply IH;try assumption;intros j V;apply Fit;right;exact V.
Qed.
End Qz55c.

Module Qz55d.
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
Import Qz54a Qz50 Qz159 Qz3e.
Import Qz54b.
Import Qz54c.
Import alignment byte.
Import Qz558.

Import SourceSemantics Parameters.
Import Qz559.
Import Qz55a Qz164.
Import Qz55b.
Import Qz55c Qz50 Qz3e.
Lemma different_keys_frame {F} (s t:state 64 F) a b size:state_frame t=state_frame s ->
different_keys t a b size ->different_keys s a b size.
Proof.
intros Fr;unfold different_keys,loaded_byte;rewrite(f_equal (@memory 64 F) Fr:memory t=memory s),
(f_equal (@memaddrs 64 F) Fr:memaddrs t=memaddrs s),(f_equal (@be 64 F) Fr:be t=be s);auto.
Qed.
Lemma comparison_loop_rejection {F} (body:prog 64) offs d full(s t:state 64 F) a b i size:
body=streaming_checks offs d ->(forall off,List.In off offs ->off<d) ->
counter_effect ci body=Some d ->counter_effect cn body=Some 0 ->
framed(strlit "a")body=true ->framed(strlit "b")body=true ->read_only(fun _=>false)body=true ->
(full=false ->d=1) ->size+d<dimword 64 ->mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->
i<=size ->cursor s ci cn i size ->
evaluate(While(chunk_guard ci cn d full)body,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
intros Shape Fits Inc Keep FA FB RO Unit Fit;remember(clock s) as fuel;revert s Heqfuel i.
induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> i Map A B Le Cur Run;rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;
rewrite(chunk_guard_eval _ _ _ _ _ _ _ Cur Le Fit Unit) in Run.
destruct(N.leb_spec (i+d) size) as [Room|];[|discriminate Run].
cbn [ValWord] in Run;change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run;
destruct(clock s=?0) eqn:Zero;[discriminate Run|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in Run.
destruct Cur as (I & Len);pose proof(counter_effect_sound _ _ _ Inc (dec_clock s) _ I) as Next.
pose proof(counter_effect_sound _ _ _ Keep (dec_clock s) _ Len) as Same.
destruct(evaluate(body,dec_clock s)) as [[rr|] u] eqn:Step;[destruct rr|];try discriminate Run;try contradiction.
- injection Run as Rv End;subst;exact(streaming_rejection _ (dec_clock s) _ _ _ _ _ _ Fits Room (proj2 Map) A B I Step).
- pose proof(@read_only_observation F _ (fun y=>y) (fun _=>false) ltac:(intros f Bad;discriminate Bad) body RO (dec_clock s) u _ (proj1 Map) Step) as Frame.
apply(different_keys_frame s u _ _ _ Frame).
pose proof(evaluate_clock _ _ _ _ Step) as Cl;cbn [clock dec_clock set_clock] in Cl;rewrite word_add_n2w in Next;rewrite(proj1 WORD_ADD_0) in Same.
eapply(IH (clock u) ltac:(lia) u eq_refl (i+d) (mapped_preserved _ _ _ _ Step Map));try exact Room;try exact Run;try exact(conj Next Same).
+ unfold has_word;rewrite(framed_sound _ _ FA _ _ _ Step Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound _ _ FB _ _ _ Step Logic.I);exact B.
Qed.
End Qz55d.

Module Qz55e.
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
Import Qz54a Qz50 Qz159 Qz3e.
Import Qz54b.
Import Qz54c.
Import alignment byte.
Import Qz558.

Import SourceSemantics Parameters.
Import Qz559.
Import Qz55a Qz164.
Import Qz55b.
Import Qz55c Qz50 Qz3e.
Import Qz55d.
Theorem memeq_suffix_reject {F} (s t:state 64 F) a b i size:
mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->i<=size ->
size+8<dimword 64 ->cursor s ci cn i size ->
evaluate(scan_suffix ci cn cmp_parts,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->different_keys s a b size.
Proof.
intros M A B Bound Fit Cur Run;destruct comparison_checks as (_ & _ & Group & Last).
set(g:=chunk ci cn 8(byte_block cmp_parts)).
pose proof(comparison_segment i size 8 true _ Bound ltac:(lia) Fit ltac:(discriminate) Group s Cur) as Post.
change(evaluate(Seq g (Seq (While(chunk_guard ci cn 1 false)(last_byte cmp_parts)) (panLang.Return(panLang.Const(n2w 1)))),s)=(Some(panSem.Return(ValWord(n2w 0))),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run;fold g in Post.
destruct(evaluate(g,s)) as [[r|] u] eqn:Loop.
- injection Run as R End;subst r u.
exact(comparison_loop_rejection (byte_block cmp_parts) byte_group 8 true s t a b i size eq_refl
ltac:(intros off In;cbn [byte_group List.In] in In;lia) eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) Fit M A B Bound Cur Loop).
- unfold g,chunk in Loop;rewrite Loop in Post;specialize(proj2 Post eq_refl) as Next.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While(chunk_guard ci cn 1 false)(last_byte cmp_parts),u)) as [[r|] z] eqn:Tail.
2:{ rewrite evaluate_eqn in Run;cbn [evaluate_body eval] in Run;destruct(_<=?_) in Run;discriminate Run. }
injection Run as R End;subst r z.
pose proof(@read_only_observation F _ (fun y=>y) (fun _=>false) ltac:(intros f Bad;discriminate Bad) g eq_refl s u _ (proj1 M) Loop) as Frame.
apply(different_keys_frame s u _ _ _ Frame).
refine(comparison_loop_rejection (last_byte cmp_parts) [0] 1 false u t a b (chunk_end i size 8) size eq_refl
ltac:(intros off [Eq|Bad];[subst;reflexivity|contradiction]) eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(auto) ltac:(lia)
(mapped_preserved _ _ _ _ Loop M) _ _ (chunk_end_le _ _ _ Bound) Next Tail).
+ unfold has_word;rewrite(framed_sound (strlit "a") g eq_refl _ _ _ Loop Logic.I);exact A.
+ unfold has_word;rewrite(framed_sound (strlit "b") g eq_refl _ _ _ Loop Logic.I);exact B.
Qed.
End Qz55e.

Module Qz55f.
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
Import Qz54a Qz50 Qz159 Qz3e.
Import Qz54b.
Import Qz54c.
Import alignment byte.
Import Qz558.

Import SourceSemantics Parameters.
Import Qz559.
Import Qz55a Qz164.
Import Qz55b.
Import Qz55c Qz50 Qz3e.
Import Qz55d.
Import Qz55e Qz551.
Theorem rejected_access_key {F} (s t:state 64 F) a b size:
mapped s ->has_word s(strlit "a")a ->has_word s(strlit "b")b ->has_word s cn(n2w size) ->
(size=20 \/size=52) ->evaluate(function_body guestFn_memeq,s)=(Some(panSem.Return(ValWord(n2w 0))),t) ->
different_keys s a b size.
Proof.
intros M A B Len Width Run;rewrite <-cmp_program_shape in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run) as (zero & fin & [= <-] & Body & _).
set(st:=set_var ci(ValWord(n2w 0))s) in *.
assert(AS:has_word st(strlit "a")a) by(apply bind_other;[discriminate|exact A]).
assert(BS:has_word st(strlit "b")b) by(apply bind_other;[discriminate|exact B]).
assert(LS:has_word st cn(n2w size)) by(apply bind_other;[discriminate|exact Len]).
change(evaluate(Seq(If(alignment_test cmp_parts)aligned_comparisons panLang.Skip)(scan_suffix ci cn cmp_parts),st)=(Some(panSem.Return(ValWord(n2w 0))),fin)) in Body.
apply(different_keys_frame s st _ _ _ eq_refl).
rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Body;cbn [evaluate_body] in Body.
destruct(eval st(alignment_test cmp_parts)) as [[[flag]| | ]|];try discriminate Body;destruct(negb _).
- destruct Width as [->| ->].
+ rewrite(aligned_account_arm st LS) in Body;destruct(evaluate(fixed_comparisons account_checks,st)) as [[rr|] u] eqn:E;
[injection Body as -> _|contradiction(fixed_comparisons_exit _ _ _ E)].
apply(fixed_comparisons_reject account_checks st u a b 20);[intros single off In;cbn [account_checks List.In] in In;repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;vm_compute;discriminate || reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
+ rewrite(aligned_storage_arm st LS) in Body;destruct(evaluate(fixed_comparisons storage_checks,st)) as [[rr|] u] eqn:E;
[injection Body as -> _|contradiction(fixed_comparisons_exit _ _ _ E)].
apply(fixed_comparisons_reject storage_checks st u a b 52);[intros single off In;cbn [storage_checks List.In] in In;repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-;vm_compute;discriminate || reflexivity|exact(proj2 M)|exact AS|exact BS|exact E].
- rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body;
apply(memeq_suffix_reject st fin a b 0 size M AS BS (N.le_0_l _) ltac:(destruct Width as [->| ->];reflexivity) (conj(bind_same _ _ _) LS) Body).
Qed.
End Qz55f.

Module Qz560.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526.
Import Qz554 Qz187 Qz15a.

Import Qz557.
Import Qz188 Qz178 Qz176 Qz179 Qz2d Qz154 Qz2a Qz50 Qz3e.
Import Qz55f Qz558 Qz551 Qz55d.
Import Qz549 Qz54b Qz54c.
Definition key_bit {F} (s:state 64 F) addr (d:word 64):=
option_map(fun byte=>byte_hit(w2n byte)(w2n d mod 8))(loaded_byte s(addr+n2w(w2n d / 8))%w).
End Qz560.

Module Qz561.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz546 Qz544.
Import alignment.
Import Qz538 Qz547 Qz54d Qz553 Qz54c Qz560.
Definition key_above_table (order:word 64) cap key:=w2n order+(cap+1)*8<=w2n(key:word 64).
End Qz561.

Module Qz562.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz546 Qz544.
Import alignment.
Import Qz538 Qz547 Qz54d Qz553 Qz54c Qz560.
Import Qz561 Qz545 Qz91 Qzd2 Qz14f Qz184 Qz518.
Lemma leaf_copy_separated {F} (s t:state 64 F) tab keys (nodes:word 64) idx stride size :
code s=guest_table -> has_word s (strlit "t") tab ->
memaddrs s (tab+n2w 32)%w -> gas_cell s tab 32=panSem.Word keys ->
has_word s (strlit "n") (n2w idx) -> has_word s (strlit "stride") (n2w stride) -> has_word s (strlit "klen") (n2w size) ->
w2n tab+88<=w2n keys -> w2n keys+idx*stride+size<=w2n nodes ->
w2n keys+idx*stride<dimword 64 -> size+32<dimword 64 ->
evaluate(leaf_copy,s)=(None,t) ->
locals t=locals s /\ (forall off,off+8<=88 -> gas_cell t tab off=gas_cell s tab off) /\
(forall a,w2n nodes<=w2n a \/ w2n a+8<=w2n tab -> memory t a=memory s a) /\
Qzd2.work_at s leaf_copy (49+96*(size/8+size mod 8)).
Proof.
intros C T Dom Key I Str Len Below Above Addr Fit Run.
assert (D:eval s leaf_copy_dest=Some(ValWord(keys+n2w(idx*stride))%w)).
{ unfold leaf_copy_dest;cbn [eval extra.OPT_MMAP];rewrite (header_read_at _ _ _ _ T Dom Key),I,Str.
change (Some(ValWord(keys+((n2w idx*n2w stride)+n2w 0))%w)=Some(ValWord(keys+n2w(idx*stride))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof (frame_slot_offset keys (idx*stride) Addr) as Address.
destruct (copy_call_range s t leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) _ size C D Len Fit ltac:(rewrite Address;pose proof (w2n_lt nodes);lia) Run) as (Loc & O).
split;[exact Loc|split;[intros off B;apply O;left;rewrite Address,frame_slot_offset by (pose proof(w2n_lt keys);lia);lia|split]].
- intros a B;apply O;rewrite Address;lia.
- pose proof (copy_call_fine s leaf_copy_dest (Var Local(strlit "key")) (Var Local(strlit "klen")) size C Len Fit) as Price.
replace (49+96*(size/8+size mod 8)) with (11+(38+96*(size/8+size mod 8))) by lia;exact Price.
Qed.
Lemma constructed_leaf_separated {F} (s t:state 64 F) tab idx size stride keys nodes order pos cap value ret:
code s=guest_table -> has_word s (strlit "t") tab -> has_word s (strlit "n") idx ->
FLOOKUP (locals s) (strlit "value")=Some(Val value) ->
leaf_array_layout s tab idx size stride keys nodes order pos cap ->
evaluate(leaf_after_node,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a \/ w2n a+8<=w2n tab ->~internal_cells nodes idx a ->a<>order_slot order pos ->a<>(tab+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code T I V (Ranges & Ix & Bound & Low & Room & Small & Len & Str & Key & Nodes & Count & Ord) Run.
destruct (returned_decl _ _ _ _ _ _ _ Run) as (len & last & Read & Tail & ->).
rewrite (header_read_at _ _ _ _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
set (one:=set_var (strlit "klen") (ValWord(n2w size)) s) in *.
assert (T1:has_word one (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (w & fin & Read & Body & ->).
rewrite (header_read_at _ _ _ _ T1 (proj1 Str) (proj2 Str)) in Read;injection Read as <-.
set (two:=set_var (strlit "stride") (ValWord(n2w stride)) one) in *.
assert (T2:has_word two (strlit "t") tab) by (apply bind_other;[discriminate|exact T1]).
assert (I2:has_word two (strlit "n") idx) by (repeat (apply bind_other;[discriminate|]);exact I).
assert (K2:has_word two (strlit "klen") (n2w size)) by (apply bind_other;[discriminate|apply bind_same]).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit leaf_copy eq_refl) Body) as (u & Copy & Stores).
assert (Id:has_word two (strlit "n") (n2w(w2n idx))) by (now rewrite n2w_w2n).
destruct (leaf_copy_separated two u tab keys nodes (w2n idx) stride size Code T2 (proj1 Key) (proj2 Key) Id (bind_same _ _ _) K2 Low Room ltac:(pose proof(w2n_lt nodes);lia) Small Copy) as (Lu & Hu & Upper & _).
pose proof (proj1(evaluate_invariants _ _ _ _ Copy)) as Du.
assert (Slots:forall f x,f+8<=88 -> leaf_table_slot s tab f x -> leaf_table_slot u tab f x).
{ intros f x B (D & C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert (Vu:FLOOKUP (locals u) (strlit "value")=Some(Val value)) by (rewrite Lu;unfold two,one;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
intros a Lo Out Dist CountDist;transitivity(memory u a);[|exact(Upper a Lo)].
exact (leaf_after_copy_other u fin tab nodes idx (n2w size) value pos order cap ret Ranges Ix Bound
ltac:(unfold has_word;rewrite Lu;exact T2) ltac:(unfold has_word;rewrite Lu;exact I2) ltac:(unfold has_word;rewrite Lu;exact K2) Vu
(Slots 40 _ ltac:(lia) Nodes) (Slots 24 _ ltac:(lia) Count) (Slots 48 _ ltac:(lia) Ord) Stores a Out Dist CountDist).
Qed.
Lemma unused_leaf_separated {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall a,w2n nodes<=w2n a \/ w2n a+8<=w2n tab ->~internal_cells nodes next a ->a<>order_slot order pos ->
a<>(tab+n2w 24)%w ->a<>(tab+n2w 64)%w ->memory t a=memory s a.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros a Above Out Entry CountDist AllocDist;transitivity(memory pre a);[|exact(Outside a AllocDist)].
exact(constructed_leaf_separated pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp
(next_leaf_layout pre tab keys nodes order pos size stride cap next LayoutP Ix) Tail a Above Out Entry CountDist).
Qed.

Definition separated_query (tab order:word 64) cap (key:word 64) size :=
key_above_table order cap key \/ w2n key+size+7<=w2n tab.
Lemma separated_byte_addresses tab nodes order cap key size:
array_ranges tab nodes order cap ->separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
forall j,j<size ->let a:=byte_align(byte_offset key j) in (w2n nodes<=w2n a \/ w2n a+8<=w2n tab) /\away_from_links tab nodes cap a /\
forall pos,w2n pos<=cap ->a<>order_slot order pos.
Proof.
intros (Header & Room & Lim) Above Fit j J a;unfold separated_query,key_above_table in Above.
assert(Cell:w2n a=(w2n key+j)/8*8) by(unfold a,byte_align;rewrite w2n_align,byte_offset_value by lia;reflexivity).
split;[lia|split;[split|]].
- intros off O Eq;apply(f_equal w2n) in Eq;rewrite(frame_slot_offset tab off ltac:(pose proof(w2n_lt nodes);lia)) in Eq;lia.
- intros idx off B O Eq;apply(f_equal w2n) in Eq;assert(Small:w2n(n2w off:word 64)=off)
by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
rewrite(bounded_node_field nodes idx(n2w off)cap ltac:(pose proof(w2n_lt order);lia) B ltac:(lia)) in Eq;lia.
- intros pos Pos Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ Lim Pos) in Eq;lia.
Qed.
Theorem unused_leaf_keeps_separated_query {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value key ret:
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
separated_query tab order cap key size ->w2n key+size<=dimword 64 ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall d,w2n d<size*8 ->key_bit t key d=key_bit s key d.
Proof.
intros M T V Head Next Pos Layout Above Fit Run d Width.
set(j:=w2n d/8);assert(J:j<size) by(unfold j;apply N.Div0.div_lt_upper_bound;lia).
destruct(separated_byte_addresses _ _ _ _ _ _ (proj1 Layout) Above Fit j J) as (Lo & (Header & Nodes) & Ord).
pose proof(unused_leaf_separated _ _ _ _ _ _ _ _ _ _ _ _ _ M T V Head Next Pos Layout Run) as Frame.
unfold key_bit;fold j;f_equal;apply(frame_byte_from_cell _ _ _ _ _ Run);apply Frame;[exact Lo| |apply Ord;lia|apply Header;lia|apply Header;lia].
intros(off & In & Eq);apply(Nodes next off Next ltac:(cbn [List.In] in In;lia));exact Eq.
Qed.
End Qz562.

Module Qz563.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53e Qz53f.
Import Qz543 Qz548.
Lemma split_field_preserved {F} (s t:state 64 F) tab nodes order cap ni nl n p ret j off:
array_ranges tab nodes order cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->off<32 ->
off<>0 ->(off<>8 /\off<>16 \/j<>ni /\j<>p) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes j(n2w off))=memory s(node_field_word nodes j(n2w off)).
Proof.
intros (Low & Room & Limit) BI BL BN BP BJ Small NZ Kind T Read I L N P Run.
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run (node_field_word nodes j(n2w off))) as [Same|(w & Val & In)];[exact Same|exfalso].
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Hdr:(tab+n2w 56)%w<>node_field_word nodes j(n2w off)) by
(apply(header_outside_nodes tab nodes cap j (n2w off) 56 Sep BJ);[rewrite w2n_n2w,N.mod_small;[exact Small|change(off<18446744073709551616);lia]|reflexivity]).
unfold relink_word_pairs in In;cbn [List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply (f_equal fst) in Eq;cbn [fst] in Eq.
all:try contradiction.
all:match type of Eq with node_field_word _ ?i (n2w ?k)=_=>pose proof(node_address_unique nodes order cap i j k off Room ltac:(assumption) BJ ltac:(reflexivity) Small Eq) as [EI EO];intuition congruence end.
Qed.
End Qz563.

Module Qz564.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.




Lemma link_value {F} (s:state 64 F) nodes i off w:node_link s nodes i off w ->node_word s nodes i off=w.
Proof. unfold node_link,node_word;intros E;rewrite E;reflexivity. Qed.
End Qz564.

Module Qz565.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53e Qz53f.
Import Qze6 Qz3e.
Definition root_bindings {F} (s:state 64 F) tab ni:=
has_word s(strlit "t")tab /\has_word s(strlit "ni")ni /\has_word s(strlit "p")(n2w 0).
Definition publishes_root {F} p tab ni:=forall(s t:state 64 F) ret,root_bindings s tab ni ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->gas_cell t tab 56=Word ni.
Lemma root_seq_prefix {F} head tail tab ni:
all_returns(fun _=>false)head=true ->
framed(strlit "t")head=true ->framed(strlit "ni")head=true ->framed(strlit "p")head=true ->
@publishes_root F tail tab ni ->@publishes_root F (Seq head tail) tab ni.
Proof.
intros No FT FI FP Post s t ret (T & I & P) Run.
destruct(seq_return_after head tail s t ret (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros;discriminate) head No) Run)
as (u & H & E);apply(Post u t ret);[|exact E].
unfold root_bindings,has_word in *;rewrite(framed_sound _ _ FT s u None H Logic.I),
(framed_sound _ _ FI s u None H Logic.I),(framed_sound _ _ FP s u None H Logic.I);auto.
Qed.
Definition publish_choice:=site [right_seq;right_seq;right_seq;right_seq] relink_fields.
Lemma publish_choice_root {F} tab ni:@publishes_root F publish_choice tab ni.
Proof.
intros s t ret (T & I & P) Run.
change(evaluate(Seq (site [left_seq] publish_choice) (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in Run.
destruct(seq_return_after _ _ _ _ _ (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros;discriminate) (site [left_seq] publish_choice) eq_refl) Run)
as (u & Write & Done).
rewrite evaluate_eqn in Done;cbn [evaluate_body eval] in Done;destruct(_<=?_) in Done;[injection Done as _ <-|discriminate Done].
change(evaluate(If (Cmp Equal (Var Local(strlit "p"))(panLang.Const(n2w 0))) (Store(Qz1.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")))
(match site [left_seq] publish_choice with If _ _ q=>q|_=>panLang.Skip end),s)=(None,u)) in Write.
rewrite evaluate_eqn in Write;cbn [evaluate_body eval] in Write;rewrite P in Write.
change(evaluate(Store(Qz1.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")),s)=(None,u)) in Write.
exact(proj1(proj2(stored_word s u _ (Var Local(strlit "ni")) _ _ (increment_eval _ _ _ (n2w 56) T) I Write))).
Qed.
Lemma returning_relink_fields_root {F} tab ni:@publishes_root F relink_fields tab ni.
Proof.
let p:=eval cbv [relink_fields insertion_relink insertion_internal insertion_allocations site function_body guestFn_htab_set panLang.body] in relink_fields in change(@publishes_root F p tab ni).
do 4 (apply root_seq_prefix;[reflexivity|reflexivity|reflexivity|reflexivity|]).
apply publish_choice_root.
Qed.
Theorem returning_root_relink {F} (s t:state 64 F) tab nodes ni ret:
root_bindings s tab ni ->eval s(table_arg 40)=Some(ValWord nodes) ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->gas_cell t tab 56=Word ni.
Proof.
intros (T & I & P) Read Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(table_arg 40))relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
eapply returning_relink_fields_root;[|exact Run];unfold root_bindings;repeat split;apply bind_other;[discriminate|exact T|discriminate|exact I|discriminate|exact P].
Qed.
End Qz565.

Module Qz566.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz538 Qz548.
Lemma relink_order_frame {F} (s t:state 64 F) tab nodes order cap ni nl n p ret j:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
memory t(order_slot order j)=memory s(order_slot order j).
Proof.
intros Layout BI BL BN BP BJ T Read I L N P Run.
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run (order_slot order j)) as [Same|(w & Val & In)];[exact Same|exfalso].
pose proof Layout as (Low & Room & Limit).
assert(Hdr:(tab+n2w 56)%w<>order_slot order j).
{ intro Eq;apply(f_equal w2n) in Eq;rewrite(order_slot_unsigned _ _ _ Limit BJ) in Eq;
unfold word_add in Eq;rewrite w2n_n2w in Eq;change(w2n(n2w 56:word 64)) with 56 in Eq;change(dimword 64) with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia. }
unfold relink_word_pairs in In;cbn [List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply(f_equal fst) in Eq;cbn [fst] in Eq.
all:first[contradiction|match type of Eq with node_field_word _ ?i (n2w ?k)=_=>exact(proj1(compacted_node_separate tab nodes order cap i i j k Layout ltac:(assumption) ltac:(assumption) BJ ltac:(reflexivity)) Eq) end].
Qed.
End Qz566.

Module Qz567.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz51b Qz526.
Lemma initialize_node_domains {F} fields (s t:state 64 F) nodes idx bit ret:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")idx ->has_word s(strlit "bit")bit ->
evaluate(initialize_node fields,s)=(Some(panSem.Return ret),t) ->
forall k,List.In k(map fst fields) ->memaddrs s(node_field_word nodes idx(n2w k)).
Proof.
revert s;induction fields as [|[off use_bit] tl IH];intros s Ns I Bit Run k In;[contradiction|].
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Put & Body).
pose proof(proj1(store_keeps_bindings _ _ _ _ Put)) as Lu.
destruct In as [<-|In].
- assert(V:eval s(if use_bit then Var Local(strlit "bit") else panLang.Const(n2w 0))=Some(ValWord(if use_bit then bit else n2w 0))) by(destruct use_bit;[exact Bit|reflexivity]).
exact(proj1(stored_word _ _ _ _ _ _ (node_field_eval s _ _ _ (n2w off) Ns I) V Put)).
- rewrite <-(proj1(evaluate_invariants _ _ _ _ Put)).
apply(IH u ltac:(unfold has_word;rewrite Lu;exact Ns) ltac:(unfold has_word;rewrite Lu;exact I) ltac:(unfold has_word;rewrite Lu;exact Bit) Body k In).
Qed.
Theorem unused_internal_domains {F} (s t:state 64 F) tab nodes next cap bit ret:
code s=guest_table ->has_word s(strlit "t")tab ->has_word s(strlit "bit")bit ->
unused_node_header s tab next cap ->w2n next<=w2n cap ->leaf_table_slot s tab 40 nodes ->
evaluate(function_body guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
forall k,List.In k [0;8;16;24] ->memaddrs s(node_field_word nodes next(n2w k)).
Proof.
intros C T Bit Head Bound Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")] internal_after_alloc,s)=(Some(panSem.Return ret),t)) in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & Args & Look & Call & Tail & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite T in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
destruct(allocate_unused_node entry z tab next cap id eq_refl Head Bound Call) as (-> & Count & Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st) in * end.
assert(Tp:has_word pre(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
assert(Read:eval pre(table_arg 40)=Some(ValWord nodes)).
{ apply(header_read_at _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 64)%w) by(intro Eq;pose proof(proj1(offset_equal tab 40 64 ltac:(reflexivity) ltac:(reflexivity)) Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (v & last & Get & Init & ->);change(eval pre(table_arg 40)=Some v) in Get;rewrite Read in Get;injection Get as <-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st) in Init end.
assert(Bp:has_word pre(strlit "bit")bit) by(apply bind_other;[discriminate|exact Bit]).
assert(Np:has_word pre(strlit "n")next) by apply bind_same.
intros k In;change(memaddrs entry(node_field_word nodes next(n2w k)));rewrite <-(proj1(evaluate_invariants _ _ _ _ Call)).
change(memaddrs stores(node_field_word nodes next(n2w k))).
apply(initialize_node_domains internal_fields stores last nodes next bit ret ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact Np]) ltac:(apply bind_other;[discriminate|exact Bp]) Init k In).
Qed.
End Qz567.

Module Qz568.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz546 Qz544.
Import Qz547 Qz543 Qz538 Qz51c.
Theorem unused_leaf_old_records {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
(forall i off,w2n i<=cap ->i<>next ->off<32 ->memory t(node_field_word nodes i(n2w off))=memory s(node_field_word nodes i(n2w off))) /\
(forall j,w2n j<w2n pos ->memory t(order_slot order j)=memory s(order_slot order j)).
Proof.
intros M T V H B P Lay Run;pose proof(unused_leaf_other _ _ _ _ _ _ _ _ _ _ _ _ _ M T V H B P Lay Run) as Keep.
pose proof(proj1 Lay) as R;pose proof R as (Lo & NR & OR).
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64) by(pose proof(w2n_lt order);lia).
assert(O:forall off,off<32 ->w2n(n2w off:word 64)=off) by(intros off Small;rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
assert(Below:forall f,f<88 ->w2n(tab+n2w f)%w<w2n nodes).
{ intros f Small;unfold word_add;rewrite !w2n_n2w;change(dimword 64) with 18446744073709551616;pose proof(w2n_lt nodes);repeat rewrite N.mod_small by lia;lia. }
assert(Header:forall a,w2n nodes<=w2n a ->forall f,f<88 ->a<>(tab+n2w f)%w) by(intros a Above f Small ->;pose proof(Below f Small);lia).
split.
- intros i off I D Small;assert(A:w2n nodes<=w2n(node_field_word nodes i(n2w off))) by(rewrite(bounded_node_field nodes i(n2w off)cap Fit I ltac:(rewrite O by exact Small;exact Small));lia).
apply Keep;[exact A| |exact(proj1(compacted_node_separate tab nodes order cap i i pos off R I I ltac:(lia) Small))|apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
intros (k & In & Eq);apply D;exact(proj1(node_address_unique nodes order cap i next off k NR I B Small ltac:(cbn [List.In] in In;lia) Eq)).
- intros j Earlier;assert(J:w2n j<=cap) by lia.
assert(Adr:w2n(order_slot order j)=w2n order+w2n j*8) by exact(order_slot_unsigned _ _ _ OR J).
assert(A:w2n nodes<=w2n(order_slot order j)) by lia.
apply Keep;[exact A| | |apply Header;[exact A|reflexivity]|apply Header;[exact A|reflexivity]].
+ intros(k & In & Eq);apply(proj1(compacted_node_separate tab nodes order cap next next j k R B B J ltac:(cbn [List.In] in In;lia)));symmetry;exact Eq.
+ intro Eq;apply(f_equal w2n) in Eq;rewrite Adr,(order_slot_unsigned _ pos _ OR ltac:(lia)) in Eq;lia.
Qed.
End Qz568.

Module Qz569.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186 Qz518 Qz519.
Import Qz7 Qz18.
Import Qz51a.
Import Qz526 Qz547.
Theorem unused_leaf_header_slot {F} (s t:state 64 F) tab next size stride keys nodes order pos cap value ret :
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
node_header s tab (n2w 0) next cap stride -> w2n next<=cap -> w2n pos<cap ->
insertion_table_layout s tab keys nodes order pos size stride cap ->
evaluate(function_body guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
forall off w,off+8<=88 ->off<>24 ->off<>64 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w.
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as (Ranges & Low & Room & _ & Width & Len & Str & K & N & Count & O).
pose proof Ranges as (_ & RoomN & RoomO);change (w2n heap_limit) with 2952790016 in RoomO.
assert (Small:cap+2<dimword 64 /\ size+32<dimword 64) by (change (dimword 64) with 18446744073709551616;nia).
rewrite leaf_allocation_code in Run.
destruct (returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & id & z & fin & A & L & Node & Tail & ->).
cbn [extra.OPT_MMAP eval] in A;rewrite T in A;injection A as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_node")=Some([(strlit "t",One)],(function_body guestFn_htab_new_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set (entry:=st) in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.

assert (H:unused_node_header entry tab next (n2w cap)) by (intros off w Case;apply Head;destruct Case as [Eq|[Eq|Eq]];auto).
assert (Ixw:w2n next<=w2n(n2w cap:word 64)) by (rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(in_capacity_node_globals entry z tab next (n2w cap) id (proj1 M) eq_refl H Ixw Node) as Gz.
destruct(allocate_unused_node entry z tab next (n2w cap) id eq_refl H Ixw Node) as (-> & Changed & Outside).
assert (Cp:code pre=guest_table) by (change (code z=guest_table);rewrite (evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert (Tp:has_word pre (strlit "t") tab) by (apply bind_other;[discriminate|exact T]).
assert (Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value)) by (unfold pre;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Dz:memaddrs pre=memaddrs s) by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert (Post:forall off w,off+8<=88 -> off<>64 -> leaf_table_slot s tab off w -> leaf_table_slot pre tab off w).
{ intros off w B Diff [Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z (tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply offset_equal in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:node_header pre tab (n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as [[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next (or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:insertion_table_layout pre tab keys nodes order pos size stride cap).
{ unfold insertion_table_layout;repeat first [assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
intros off w Limit CountOff NextOff Slot.
pose proof(next_leaf_layout pre tab keys nodes order pos size stride cap next LayoutP Ix) as Lp.
destruct(leaf_construction_header_result pre fin tab next size stride keys nodes order pos cap value ret Cp Tp (bind_same _ _ _) Vp Lp Tail) as (_ & Frame).
destruct(Post off w Limit NextOff Slot) as (Domain & Cell).
split;[change(memaddrs fin (tab+n2w off)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact Domain|change(gas_cell fin tab off=Word w);rewrite Frame by assumption;exact Cell].
Qed.
End Qz569.

Module Qz56a.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Lemma old_splice_edge {F} (s t:state 64 F) tab nodes order cap ni nl n p ret i off child:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n i<=cap ->
i<>ni ->(off=8 \/off=16) ->valid_field s nodes i off child ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
valid_field t nodes i off child \/(i=p /\valid_field t nodes i off ni).
Proof.
intros (Hdr & Room & Lim) BI BL BN BP Index Fresh O (V & D) T Read I L N P Run.
assert(D':memaddrs t(node_field_word nodes i(n2w off))) by(rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D).
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run(node_field_word nodes i(n2w off))) as [Same|(w & Hit & In)].
{ left;split;[unfold node_link;rewrite Same;exact V|exact D']. }
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
unfold relink_word_pairs in In;cbn [List.In] in In;repeat destruct In as [Eq|In];try contradiction;pose proof(f_equal snd Eq) as W;apply(f_equal fst) in Eq;cbn [snd] in W;cbn [fst] in Eq;subst w.
all:try match type of Eq with node_field_word _ ?idx(n2w ?k)=_ =>
destruct(node_address_unique nodes order cap idx i k off Room ltac:(assumption) Index ltac:(reflexivity) ltac:(lia) Eq) as (Same & Offset);
first[solve[exfalso;intuition congruence]|right;split;[symmetry;exact Same|split;assumption]] end.
exfalso;apply(header_outside_nodes tab nodes cap i(n2w off)56 Sep Index);[destruct O as [->| ->];reflexivity|reflexivity|exact Eq].
Qed.
End Qz56a.

Module Qz56b.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz56a.
Definition inserted_live (live:word 64->Prop) ni nl i:=live i \/i=ni \/i=nl.
Definition inserted_tag (tag:word 64->word 64) ni nl d bits i:=
if decide(i=ni) then d else if decide(i=nl) then bits else tag i.
Theorem general_splice_ordered {F} (s t:state 64 F) tab nodes order cap ni nl n p d bits live tag ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->
ni<>nl ->ni<>p ->~live ni ->~live nl ->live n ->(forall i,live i ->w2n i<=cap) ->
(live p ->w2n(tag p)<w2n d) ->w2n d<w2n(tag n) ->ordered_nodes s nodes bits live tag ->
valid_field s nodes ni 24 d ->valid_field s nodes nl 24 bits ->
memaddrs s(node_field_word nodes ni(n2w 8)) ->memaddrs s(node_field_word nodes ni(n2w 16)) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
ordered_nodes t nodes bits(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros Range BI BL BP Dist NP Fresh Free Sub Bound Parent Strict Tree NT LT D8 D16 T Read I L N P Run.
pose proof(Bound n Sub) as BN;pose proof(proj1(proj2(Tree n Sub))) as End.
pose proof(proj1(evaluate_invariants _ _ _ _ Run)) as Dom.
assert(Tags:forall i v,w2n i<=cap ->valid_field s nodes i 24 v ->valid_field t nodes i 24 v).
{ intros i v B (Val & M);split;[unfold node_link;rewrite(split_field_preserved s t tab nodes order cap ni nl n p ret i 24 Range BI BL BN BP B eq_refl ltac:(discriminate) ltac:(left;split;discriminate) T Read I L N P Run);exact Val|rewrite Dom;exact M]. }
set(live':=inserted_live live ni nl);set(tag':=inserted_tag tag ni nl d bits).
assert(Old:forall i,live i ->tag' i=tag i) by(intros i V;unfold tag',inserted_tag;repeat destruct(decide _);subst;intuition).
assert(New:tag' ni=d) by(unfold tag',inserted_tag;destruct(decide _);congruence).
assert(Leaf:tag' nl=bits) by(unfold tag',inserted_tag;repeat destruct(decide _);congruence).
assert(VI:live' ni) by(unfold live',inserted_live;auto).
assert(VL:live' nl) by(unfold live',inserted_live;auto).
assert(VN:live' n) by(unfold live',inserted_live;auto).
intros i [Live|[->| ->]].
- rewrite Old by exact Live;destruct(Tree i Live) as (Tag & Upper & Children).
split;[apply Tags;[apply Bound;exact Live|exact Tag]|split;[exact Upper|]].
intro Branch;destruct(Children Branch) as (l & h & EL & EH & LL & LH & LtL & LtH).
assert(Child:forall off c,off=8 \/off=16 ->valid_field s nodes i off c ->live c ->w2n(tag i)<w2n(tag c) ->
exists child,valid_field t nodes i off child /\ live' child /\w2n(tag i)<w2n(tag' child)).
{ intros off c Port Field LC Lt;destruct(old_splice_edge s t tab nodes order cap ni nl n p ret i off c Range BI BL BN BP (Bound i Live)
ltac:(intro Eq;apply Fresh;rewrite <-Eq;exact Live) Port Field T Read I L N P Run) as [Same|(-> & Replacement)].
- exists c;rewrite Old by exact LC;unfold live',inserted_live;auto.
- exists ni;rewrite New;auto. }
destruct(Child 8 l (or_introl eq_refl) EL LL LtL) as (l' & Left & LLive & Lrank).
destruct(Child 16 h (or_intror eq_refl) EH LH LtH) as (h' & Right & HLive & Hrank).
exists l',h';auto 8.
- rewrite New;split;[exact(Tags _ _ BI NT)|split;[lia|intros _]].
destruct(installed_split_links s t tab nodes order cap ni nl n p ret Range BI BL BN BP Dist
ltac:(intro Eq;apply Fresh;rewrite Eq;exact Sub) ltac:(intro Eq;apply Free;rewrite Eq;exact Sub) NP T Read I L N P Run) as (_ & _ & _ & Branches & _).
destruct Branches as [(A & B)|(A & B)];[exists nl,n|exists n,nl];rewrite Leaf,(Old n Sub);unfold valid_field;rewrite Dom;intuition lia.
- rewrite Leaf;split;[exact(Tags _ _ BL LT)|split;[reflexivity|contradiction]].
Qed.
End Qz56b.

Module Qz56c.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53e Qz53f.
Import Qz543 Qz548.
Lemma split_parent_preserved {F} (s t:state 64 F) tab nodes order cap ni nl n p ret j:
array_ranges tab nodes order cap ->
w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->w2n j<=cap ->j<>ni ->j<>nl ->j<>n ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
memory t(node_field_word nodes j(n2w 0))=memory s(node_field_word nodes j(n2w 0)).
Proof.
intros (Low & Room & Limit) BI BL BN BP BJ DI DL DN T Read I L N P Run.
destruct(insertion_relink_values _ _ _ _ _ _ _ _ _ T Read I L N P Run (node_field_word nodes j(n2w 0))) as [Same|(w & Val & In)];[exact Same|exfalso].
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Hdr:(tab+n2w 56)%w<>node_field_word nodes j(n2w 0)) by
(apply(header_outside_nodes tab nodes cap j (n2w 0) 56 Sep BJ);reflexivity).
unfold relink_word_pairs in In;cbn [List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply (f_equal fst) in Eq;cbn [fst] in Eq.
all:try contradiction.
all:match type of Eq with node_field_word _ ?i (n2w ?k)=_=>pose proof(node_address_unique nodes order cap i j k 0 Room ltac:(assumption) BJ ltac:(reflexivity) ltac:(reflexivity) Eq) as [EI EO];intuition congruence end.
Qed.
End Qz56c.

Module Qz56d.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz56a.
Import Qz56b Qz56c.
Definition splice_root (p ni root:word 64):=if decide(p=n2w 0) then ni else root.
Theorem general_splice_rollback {F} (s t:state 64 F) tab nodes order root cap ni nl n p d bits live tag ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n p<=cap ->
ni<>nl ->ni<>p ->nl<>p ->~live ni ->~live nl ->live n ->
(p=n2w 0 ->n=root) ->(live p ->w2n(tag p)<w2n d) ->w2n d<w2n(tag n) ->
rollback_tree s nodes root bits cap live tag ->
valid_field s nodes ni 24 d ->valid_field s nodes nl 24 bits ->w2n(node_word s nodes nl 16)<=cap ->
memaddrs s(node_field_word nodes ni(n2w 8)) ->memaddrs s(node_field_word nodes ni(n2w 16)) ->
has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
rollback_tree t nodes(splice_root p ni root)bits cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros Range BI BL BP Dist NP LP Fresh Free Sub Top Parent Strict (Tree & Root & Bounds & Leaves) NT LT Ord D8 D16 T Read I L N P Run.
pose proof(Bounds n Sub) as BN;pose proof(proj1(proj2(Tree n Sub))) as Width.
assert(DN:ni<>n) by(intro Eq;apply Fresh;rewrite Eq;exact Sub).
assert(LN:nl<>n) by(intro Eq;apply Free;rewrite Eq;exact Sub).
pose proof(general_splice_ordered s t tab nodes order cap ni nl n p d bits live tag ret Range BI BL BP Dist NP Fresh Free Sub Bounds Parent Strict Tree NT LT D8 D16 T Read I L N P Run) as NewOrder.
destruct(installed_split_links s t tab nodes order cap ni nl n p ret Range BI BL BN BP Dist DN LN NP T Read I L N P Run) as (Pi & Pl & Pc & _).
set(tag':=inserted_tag tag ni nl d bits);set(live':=inserted_live live ni nl).
assert(Original:forall i,live i ->tag' i=tag i) by(intros i V;unfold tag',inserted_tag;repeat destruct(decide _);subst;intuition).
assert(New:tag' ni=d) by(unfold tag',inserted_tag;destruct(decide _);congruence).
assert(OldParent:forall i,live i ->i<>n ->node_word t nodes i 0=node_word s nodes i 0).
{ intros i V Diff;unfold node_word;rewrite(split_parent_preserved s t tab nodes order cap ni nl n p ret i Range BI BL BN BP (Bounds i V)
ltac:(intro E;apply Fresh;rewrite <-E;exact V) ltac:(intro E;apply Free;rewrite <-E;exact V) Diff T Read I L N P Run);reflexivity. }
assert(Position:forall i,w2n i<=cap ->i<>ni ->i<>p ->node_word t nodes i 16=node_word s nodes i 16).
{ intros i B Fst Snd;unfold node_word;rewrite(split_field_preserved s t tab nodes order cap ni nl n p ret i 16 Range BI BL BN BP B
eq_refl ltac:(discriminate) (or_intror(conj Fst Snd)) T Read I L N P Run);reflexivity. }
assert(NewParent:live' ni /\tag' ni<>bits /\w2n(node_word t nodes ni 0)<=cap).
{ rewrite New,(link_value _ _ _ _ _ Pi);split;[unfold live',inserted_live;auto|split;[intros Eq;rewrite Eq in Strict;lia|exact BP]]. }
split;[exact NewOrder|split].
- unfold live',splice_root,inserted_live;destruct(decide(p=n2w 0));auto.
- split;[intros i [V|[->| ->]];auto|].
intros i [V|[->| ->]] isLeaf.
+ rewrite(Original i V) in isLeaf;destruct(Leaves i V isLeaf) as (OrderI & Par).
assert(NotP:i<>p) by(intro Eq;subst i;specialize(Parent V);rewrite isLeaf in Parent;lia).
rewrite(Position i (Bounds i V) ltac:(intro Eq;apply Fresh;rewrite <-Eq;exact V) NotP);split;[exact OrderI|intro Different].
destruct(decide(i=n)) as [->|Other].
* rewrite(link_value _ _ _ _ _ Pc);exact NewParent.
* assert(NotRoot:i<>root).
{ unfold splice_root in Different;destruct(decide(p=n2w 0)) as [Zero|];[rewrite <-(Top Zero);exact Other|exact Different]. }
destruct(Par NotRoot) as (VP & Branch & Grand).
rewrite(OldParent i V Other);set(pa:=node_word s nodes i 0) in *.
split;[unfold live',inserted_live;auto|split;[rewrite(Original pa VP);exact Branch|]].
destruct(decide(pa=n)) as [->|Ne];[rewrite(link_value _ _ _ _ _ Pc);exact BI|rewrite(OldParent pa VP Ne);exact Grand].
+ rewrite New in isLeaf;rewrite isLeaf in Strict;lia.
+ rewrite(Position nl BL ltac:(congruence) LP);split;[exact Ord|intro Diff;rewrite(link_value _ _ _ _ _ Pl);exact NewParent].
Qed.
End Qz56d.

Module Qz56e.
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
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Import Qz554.
Lemma break_at_split {F} (s t:state 64 F) nodes i d b:
has_word s(strlit "nodes")nodes ->has_word s(strlit "n")i ->has_word s(strlit "d")d ->valid_field s nodes i 24 b ->
evaluate(insert_body,s)=(Some panSem.Break,t) ->w2n d<=w2n b.
Proof.
intros B I D (V & Dom) E.
pose proof(node_read s nodes i 24 _ b B I V Dom) as Read.
let literal:=eval cbv [insert_body insert_loop insert_path site function_body guestFn_htab_set panLang.body] in insert_body in change insert_body with literal in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;unfold node_field_address in Read;rewrite Read in E.
destruct (bool_decide _) in E;[|discriminate E].
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>set (inner:=st) in *;destruct (evaluate(Seq p q,inner)) as [out z] eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn [evaluate_body] in Body;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in Body;cbn [evaluate_body] in Body.
assert (Bi:has_word inner (strlit "b") b) by apply bind_same.
assert (Di:has_word inner (strlit "d") d) by (apply bind_other;[discriminate|exact D]).
fold before_diff_test in Body;rewrite (before_diff_eval _ _ _ Bi Di) in Body.
destruct(N.ltb_spec(w2n b)(w2n d)) as [Lower|Stop];[|exact Stop].
change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body;cbn [ValWord] in Body;
change(negb(bool_decide((n2w 0:word 64)=n2w 0))) with false in Body.
rewrite(evaluate_eqn panLang.Skip) in Body;cbn [evaluate_body] in Body.
exfalso;lazymatch type of Body with evaluate(?q,_)=_=>exact(falls_through_sound q eq_refl _ _ _ Body) end.
Qed.
End Qz56e.

Module Qz56f.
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
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Import Qz554.
Import Qz56e.
Definition insertion_parent (live:word 64->Prop)(tag:word 64->word 64)(edge:word 64->word 64->Prop)(root d p i:word 64):=
(p=n2w 0 /\ i=root) \/ (live p /\ w2n(tag p)<w2n d /\edge p i).
Definition known_edges {F} (s:state 64 F) nodes (bits:word 64)(live:word 64->Prop)(tag:word 64->word 64) (edge:word 64->word 64->Prop):=
forall p i,live p ->tag p<>bits ->(node_link s nodes p 8 i \/node_link s nodes p 16 i) ->edge p i.
Theorem bracketed_insert_walk {F} (s t:state 64 F) nodes root d bits live tag edge:
(forall i,live i ->i<>n2w 0) ->ordered_nodes s nodes bits live tag ->known_edges s nodes bits live tag edge ->
has_word s(strlit "nodes")nodes ->has_word s(strlit "d")d ->w2n d<=w2n bits ->
(exists i p,has_word s(strlit "n")i /\live i /\has_word s(strlit "p")p /\insertion_parent live tag edge root d p i) ->
evaluate(insert_loop,s)=(None,t) ->exists i p,has_word t(strlit "n")i /\live i /\has_word t(strlit "p")p /\
insertion_parent live tag edge root d p i /\w2n d<=w2n(tag i).
Proof.
intros NZ;remember(clock s) as fuel;revert s Heqfuel;induction fuel as [fuel IH] using(well_founded_induction N.lt_wf_0).
intros s -> Tree Edges B D Cut (i & p & I & Live & P & Parent) Run.
rewrite insert_shape,evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
cbn [cursor_guard eval] in Run;rewrite I in Run;cbn [ValWord word_cmp] in Run;destruct(bool_decide(i=n2w 0)) eqn:Zero;
[apply bool_decide_spec in Zero;contradiction(NZ i Live)|].
change(negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Run;destruct(clock s=?0) eqn:Z in Run;[discriminate Run|apply N.eqb_neq in Z].
destruct(evaluate(insert_body,dec_clock s)) as [rr u] eqn:E in Run.
destruct(Tree i Live) as (Tag & Width & Children).
assert(Repeat:repeats_loop rr=true ->exists j,live j /\edge i j /\w2n(tag i)<w2n d /\
u=set_var(strlit "n")(ValWord j)(set_var(strlit "p")(ValWord i)(dec_clock s))).
{ intros Rep;destruct(decide(tag i=bits)) as [Leaf|Branch].
- exfalso;destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) i i rr B I D Tag ltac:(rewrite Leaf;lia) E Rep) as (Lt & _);rewrite Leaf in Lt;lia.
- destruct(Children Branch) as (l & h & L & H & VL & VH & _).
destruct(insertion_child_step (dec_clock s) u nodes i d (tag i) l h rr B I D Tag ltac:(auto) E Rep) as (Lt & [Left|Right]).
+ exists l;split;[exact VL|split;[apply Edges;[exact Live|exact Branch|left;exact(proj1 L)]|auto]].
+ exists h;split;[exact VH|split;[apply Edges;[exact Live|exact Branch|right;exact(proj1 H)]|auto]]. }
assert(Again:repeats_loop rr=true ->evaluate(insert_loop,u)=(None,t) ->exists i p,has_word t(strlit "n")i /\live i /\has_word t(strlit "p")p /\
insertion_parent live tag edge root d p i /\w2n d<=w2n(tag i)).
{ intros Rep Next;pose proof(evaluate_clock _ _ _ _ E) as Cl;cbn [clock dec_clock set_clock] in Cl.
assert(Decrease:clock u<clock s) by lia.
destruct(Repeat Rep) as (j & V & Link & Lt & ->).
eapply(IH _ Decrease _ eq_refl Tree Edges);[apply bind_other;[discriminate|apply bind_other;[discriminate|exact B]]|apply bind_other;[discriminate|apply bind_other;[discriminate|exact D]]|exact Cut| |exact Next].
exists j,i;split;[apply bind_same|split;[exact V|split;[apply bind_other;[discriminate|apply bind_same]|right;auto]]]. }
destruct rr as [[]|];try discriminate Run;try solve[apply Again;[reflexivity|exact Run]].
injection Run as <-;exists i,p;split;[|split;[exact Live|split;[|split;[exact Parent|exact(break_at_split (dec_clock s) u nodes i d (tag i) B I D Tag E)]]]].
- unfold has_word;rewrite(insert_break_binding _ _ (strlit "n") ltac:(discriminate) E);exact I.
- unfold has_word;rewrite(insert_break_binding _ _ (strlit "p") ltac:(discriminate) E);exact P.
Qed.
End Qz56f.

Module Qz570.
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
Import Qz18 Qz15a Qz15b Qz2b Qz157 Qz159 Qz24 Qz158 Qzf Qz107 Qz7d Qz0.
Import Qz177 Qz131.

Import Qz56f Qz554 Qz187 Qz179 Qz49 Qz8c Qz50.
Definition recorded_edge {F}(s:state 64 F) nodes (p i:word 64):=node_link s nodes p 8 i \/node_link s nodes p 16 i.
End Qz570.

Module Qz571.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz51c Qz53e Qz53f.
Import Qze6 Qz3e.
Import Qz565 Qz528 Qz529.
Fixpoint sequence_prefix (k:nat)(p:prog 64):prog 64:=
match k,p with S n,Seq h t=>Seq h(sequence_prefix n t)|_,_=>panLang.Skip end.
Fixpoint sequence_rest (k:nat)(p:prog 64):prog 64:=
match k,p with S n,Seq _ t=>sequence_rest n t|_,_=>p end.
Lemma cut_sequence {F} k p (s:state 64 F):
evaluate(Seq(sequence_prefix k p)(sequence_rest k p),s)=evaluate(p,s).
Proof.
revert p s;induction k as [|k IH];intros p s.
- cbn [sequence_prefix sequence_rest];rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip);reflexivity.
- destruct p;try solve[cbn [sequence_prefix sequence_rest];rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip);reflexivity].
cbn [sequence_prefix sequence_rest];rewrite(evaluate_eqn(Seq(Seq _ _) _));cbn [evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Seq p1 _)),(evaluate_eqn(Seq p1 p2));cbn [evaluate_body];rewrite !fix_clock_evaluate.
destruct(evaluate(p1,s)) as [[r|] u];[reflexivity|pose proof(IH p2 u) as K;rewrite(evaluate_eqn(Seq _ _)) in K;cbn [evaluate_body] in K;rewrite fix_clock_evaluate in K;exact K].
Qed.
Definition splice_prefix:=sequence_prefix 4 relink_fields.
Theorem before_publish_choice {F} (s t:state 64 F) ret:
evaluate(relink_fields,s)=(Some(panSem.Return ret),t) ->
exists u,evaluate(splice_prefix,s)=(None,u) /\evaluate(publish_choice,u)=(Some(panSem.Return ret),t).
Proof.
intro Run;rewrite <-(cut_sequence 4 relink_fields s) in Run.
apply(seq_return_after splice_prefix publish_choice s t ret (all_returns_sound(fun _=>false)(fun _=>False)ltac:(intros;discriminate)splice_prefix eq_refl) Run).
Qed.
Example reflected_prefix_writes:scalar_writes splice_prefix=Some(firstn 7 relink_write_terms).
Proof. vm_compute;reflexivity. Qed.
End Qz571.

Module Qz572.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz528 Qz51c.
Import Qz571 Qz529 Qz543.
Theorem splice_prefix_footprint {F} (s t:state 64 F) tab nodes ni nl n p:
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(splice_prefix,s)=(None,t) ->locals t=locals s /\ (forall cell,
memory t cell=memory s cell \/exists w,memory t cell=Word w /\ List.In(cell,w)(firstn 7(relink_word_pairs tab nodes ni nl n p))).
Proof.
intros T Nodes I Leaf Sub Parent Run.
assert(Facts:forall(u:state 64 F) a k,locals u=locals s ->List.In(a,k)(firstn 7 relink_write_terms) ->exists dest w,eval u a=Some(ValWord dest) /\has_word u k w /\List.In(dest,w)(firstn 7(relink_word_pairs tab nodes ni nl n p))).
{
intros u a k Loc In;unfold relink_write_terms in In;cbn [firstn List.In] in In.
assert(B:forall key v,has_word s key v->has_word u key v) by(unfold has_word;intros;rewrite Loc;assumption).
repeat destruct In as [Eq|In];try contradiction;injection Eq as <- <-.
all:eexists;eexists;split;[first[eapply node_field_eval;apply B;eassumption|apply increment_eval;apply B;exact T]|split;[apply B;eassumption|unfold relink_word_pairs;cbn [firstn List.In];tauto]].
}
destruct(scalar_writes_sound _ _ reflected_prefix_writes s t _ _ Facts Run) as (Mem & Loc);auto.
Qed.
Lemma splice_keeps_parent {F} (s u:state 64 F) tab nodes order cap ni nl n p:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->p<>ni ->
has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->evaluate(splice_prefix,s)=(None,u) ->
locals u=locals s /\ (forall off,off=8 \/off=16 ->memory u(node_field_word nodes p(n2w off))=memory s(node_field_word nodes p(n2w off))) /\
gas_cell u tab 56=gas_cell s tab 56.
Proof.
intros (Hdr & Room & Lim) BI BL BN BP Diff T Ns I L N P Run;destruct(splice_prefix_footprint _ _ _ _ _ _ _ _ T Ns I L N P Run) as (Loc & Mem).
assert(Sep:nodes_separate tab nodes cap) by(unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
split;[exact Loc|split].
- intros off O;destruct(Mem(node_field_word nodes p(n2w off))) as [Same|(w & V & In)];[exact Same|exfalso].
unfold relink_word_pairs in In;cbn [firstn List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply(f_equal fst) in Eq;cbn [fst] in Eq.
all:match type of Eq with node_field_word _ ?j(n2w ?k)=_=>destruct(node_address_unique nodes order cap j p k off Room ltac:(assumption) BP ltac:(reflexivity) ltac:(lia) Eq);intuition congruence end.
- destruct(Mem(tab+n2w 56)%w) as [Same|(w & V & In)];[exact Same|exfalso].
unfold relink_word_pairs in In;cbn [firstn List.In] in In;repeat destruct In as [Eq|In];try contradiction;apply(f_equal fst) in Eq;cbn [fst] in Eq.
all:match type of Eq with node_field_word _ ?j ?k=_=>apply(header_outside_nodes tab nodes cap j k 56 Sep ltac:(assumption) ltac:(reflexivity) ltac:(reflexivity));symmetry;exact Eq end.
Qed.
End Qz572.

Module Qz573.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53e Qz53f.
Import Qze6 Qz3e.
Import Qz565 Qz571 Qz540 Qz15a Qz572.
Definition publish_offset (left old:word 64):N:=if decide(left=old) then 8 else 16.

Lemma publish_choice_parent {F} (s t:state 64 F) nodes ni n p left ret:
p<>n2w 0 ->has_word s(strlit "nodes")nodes ->has_word s(strlit "ni")ni ->
has_word s(strlit "n")n ->has_word s(strlit "p")p ->valid_field s nodes p 8 left ->
evaluate(publish_choice,s)=(Some(panSem.Return ret),t) ->
forall cell,memory t cell=apply_word(node_field_word nodes p(n2w(publish_offset left n)))ni(memory s)cell.
Proof.
intros NZ Nodes I N P [L D] Run cell.
change(evaluate(Seq (site [left_seq] publish_choice) (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t)) in Run.
destruct(seq_return_after _ _ _ _ _ (all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros;discriminate) (site [left_seq] publish_choice) eq_refl) Run) as (u & Write & Done).
rewrite evaluate_eqn in Done;cbn [evaluate_body eval] in Done;destruct(_<=?_) in Done;[injection Done as _ <-|discriminate Done].
change(evaluate(If (Cmp Equal (Var Local(strlit "p"))(panLang.Const(n2w 0))) (Store(Qz1.increment(strlit "t")(n2w 56))(Var Local(strlit "ni")))
(match site [left_seq] publish_choice with If _ _ q=>q|_=>panLang.Skip end),s)=(None,u)) in Write.
rewrite evaluate_eqn in Write;cbn [evaluate_body eval] in Write;rewrite P in Write;cbn [ValWord word_cmp] in Write.
assert(E:bool_decide(p=n2w 0)=false) by(unfold bool_decide;destruct(decide _);congruence);rewrite E in Write.
change(evaluate(If(Cmp Equal (panLang.Load One(node_field_address(strlit "p")(n2w 8)))(Var Local(strlit "n")))
(Store(node_field_address(strlit "p")(n2w 8))(Var Local(strlit "ni")))
(Store(node_field_address(strlit "p")(n2w 16))(Var Local(strlit "ni"))),s)=(None,u)) in Write.
rewrite evaluate_eqn in Write;cbn [evaluate_body] in Write.
pose proof(node_read s nodes p 8 _ left Nodes P L D) as Read.
cbn [eval] in Write;cbn [eval] in Read;rewrite Read,N in Write;cbn [ValWord word_cmp] in Write.
unfold publish_offset;unfold bool_decide in Write;destruct(decide(left=n)).
all:match goal with |-context[node_field_word _ _ (n2w ?off)] =>
let A:=constr:(node_field_eval s (strlit "p") nodes p (n2w off) Nodes P) in
destruct(stored_word s u _ (Var Local(strlit "ni")) _ _ A I Write) as (_ & Hit & Miss) end.
- unfold apply_word;destruct(decide(cell=node_field_word nodes p(n2w 8))) as [At|Away];[rewrite At;exact Hit|apply Miss;exact Away].
- unfold apply_word;destruct(decide(cell=node_field_word nodes p(n2w 16))) as [At|Away];[rewrite At;exact Hit|apply Miss;exact Away].
Qed.
End Qz573.

Module Qz574.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53e Qz53f.
Import Qze6 Qz3e.
Import Qz565 Qz571 Qz540 Qz15a Qz572.
Import Qz573 Qz543.
Theorem returning_parent_edges {F} (s t:state 64 F) tab nodes order cap ni nl n p left ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
p<>ni ->p<>n2w 0 ->has_word s(strlit "t")tab ->has_word s(strlit "nodes")nodes ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
valid_field s nodes p 8 left ->evaluate(relink_fields,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 56=gas_cell s tab 56 /\
(forall off,off=8 \/off=16 ->
memory t(node_field_word nodes p(n2w off))=
if decide(off=publish_offset left n) then Word ni else memory s(node_field_word nodes p(n2w off))).
Proof.
intros Range BI BL BN BP Fresh NZ T Ns I L N P [Link Domain] Run.
destruct(before_publish_choice _ _ _ Run) as (u & Prep & Pub).
destruct(splice_keeps_parent _ _ _ _ _ _ _ _ _ _ Range BI BL BN BP Fresh T Ns I L N P Prep) as (Loc & Fields & Root).
assert(B:forall key w,has_word s key w->has_word u key w) by(unfold has_word;intros;rewrite Loc;assumption).
assert(V:valid_field u nodes p 8 left).
{ split;[unfold node_link;rewrite Fields;auto|rewrite(proj1(evaluate_invariants _ _ _ _ Prep));exact Domain]. }
pose proof(publish_choice_parent _ _ _ _ _ _ _ _ NZ (B _ _ Ns)(B _ _ I)(B _ _ N)(B _ _ P)V Pub) as Update.
destruct Range as (Hdr & Room & Lim).
assert(Off:publish_offset left n<32) by(unfold publish_offset;destruct(decide _);reflexivity).
assert(Small:w2n(n2w(publish_offset left n):word 64)=publish_offset left n) by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(publish_offset left n<18446744073709551616);lia]).
split.
- unfold gas_cell in *;rewrite Update;unfold apply_word;destruct(decide _) as [Eq|];[|exact Root].
exfalso;apply(header_outside_nodes tab nodes cap p (n2w(publish_offset left n)) 56);[unfold nodes_separate;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact BP|lia|reflexivity|exact Eq].
- intros off O;rewrite Update;unfold apply_word.
destruct(decide(off=publish_offset left n)) as [->|Diff].
+ destruct(decide _);congruence.
+ destruct(decide _) as [Eq|];[|apply Fields;exact O].
exfalso;apply Diff;exact(proj2(node_address_unique nodes order cap p p off (publish_offset left n) Room BP BP ltac:(lia) Off Eq)).
Qed.
End Qz574.

Module Qz575.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53e Qz53f.
Import Qze6 Qz3e.
Import Qz565 Qz571 Qz540 Qz15a Qz572.
Import Qz573 Qz543.
Import Qz574.
Theorem insertion_parent_edges {F} (s t:state 64 F) tab nodes order cap ni nl n p left ret:
array_ranges tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->
p<>ni ->p<>n2w 0 ->has_word s(strlit "t")tab ->eval s(table_arg 40)=Some(ValWord nodes) ->
has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
valid_field s nodes p 8 left ->evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
gas_cell t tab 56=gas_cell s tab 56 /\
(forall off,off=8 \/off=16 ->
memory t(node_field_word nodes p(n2w off))=
if decide(off=publish_offset left n) then Word ni else memory s(node_field_word nodes p(n2w off))).
Proof.
intros Range BI BL BN BP Fresh NZ T Read I L N P Field Run.
change(evaluate(Seq(Assign Local(strlit "nodes")(table_arg 40))relink_fields,s)=(Some(panSem.Return ret),t)) in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _)) in Run;
cbn [evaluate_body] in Run;rewrite Read in Run;destruct(is_valid_value _ _ _ _) in Run;[|discriminate Run].
lazymatch type of Run with evaluate(_,?u)=_=>set(mid:=u) in Run end.
exact(returning_parent_edges mid t tab nodes order cap ni nl n p left ret Range BI BL BN BP Fresh NZ
ltac:(apply bind_other;[discriminate|exact T]) ltac:(apply bind_same)
ltac:(apply bind_other;[discriminate|exact I]) ltac:(apply bind_other;[discriminate|exact L])
ltac:(apply bind_other;[discriminate|exact N]) ltac:(apply bind_other;[discriminate|exact P]) Field Run).
Qed.
End Qz575.

Module Qz576.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz18.

Import Qz529 Qz51c Qz53f.
Import Qz543 Qz548.
Import Qz53e Qz15a Qz535.
Import Qz563 Qz564 Qz565.
Import Qz566.
Import Qz56d Qz56b Qz56f Qz570 Qz575.
Theorem general_splice_indexed {F} (s t:state 64 F) tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
leaf_array_layout s tab ni size stride keys nodes order count cap ->leaf_table_slot s tab 56 root ->
rollback_tree s nodes root bits cap live tag ->(forall i,live i ->i<>n2w 0) ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(recorded_edge s nodes) root d p n ->w2n d<w2n(tag n) ->
valid_field s nodes ni 24 d ->valid_field s nodes nl 24 bits ->w2n(node_word s nodes nl 16)<=cap ->
memaddrs s(node_field_word nodes ni(n2w 8)) ->memaddrs s(node_field_word nodes ni(n2w 16)) ->
(forall j,w2n j<w2n count ->exists i,memory s(order_slot order j)=Word i /\(live i \/i=nl)) ->
has_word s(strlit "t")tab ->has_word s(strlit "ni")ni ->has_word s(strlit "nl")nl ->has_word s(strlit "n")n ->has_word s(strlit "p")p ->
evaluate(insertion_relink,s)=(Some(panSem.Return ret),t) ->
indexed_rollback_table t tab nodes order(splice_root p ni root)(n2w size)count cap(inserted_live live ni nl)(inserted_tag tag ni nl d bits).
Proof.
intros bits (Layout & BI & Count & _ & _ & _ & Len & _ & Ns0 & Ns & C & O) Root Tree NZ BL Dist IZ LZ Fresh Free Sub Par Strict TI TL Ord D8 D16 Entries T I L N P Run.
pose proof Tree as (Ordered & Top & Bounds & _);pose proof(Bounds n Sub) as BN.
assert(Cases:(p=n2w 0 /\n=root) \/(live p /\w2n(tag p)<w2n d)) by(destruct Par as [X|(V & Cut & _)];auto).
assert(BP:w2n p<=cap) by(destruct Cases as [(-> & _)|(V & _)];[apply N.le_0_l|apply Bounds;exact V]).
assert(NP:ni<>p) by(destruct Cases as [(-> & _)|(V & _)];[exact IZ|intro E;apply Fresh;rewrite E;exact V]).
assert(LP:nl<>p) by(destruct Cases as [(-> & _)|(V & _)];[exact LZ|intro E;apply Free;rewrite E;exact V]).
pose proof(header_read_at _ _ _ _ T(proj1 Ns)(proj2 Ns)) as Read.
pose proof(general_splice_rollback s t tab nodes order root cap ni nl n p d bits live tag ret Layout BI BL BP Dist NP LP Fresh Free Sub
ltac:(intro Z;destruct Cases as [(_ & ->)|(V & _)];[reflexivity|contradiction(NZ _ V Z)])
ltac:(intro V;destruct Cases as [(Z & _)|(_ & Cut)];[contradiction(NZ _ V Z)|exact Cut])
Strict Tree TI TL Ord D8 D16 T Read I L N P Run) as NewTree.
assert(Pub:gas_cell t tab 56=Word(splice_root p ni root)).
{ unfold splice_root;destruct(decide(p=n2w 0)) as [Z|Nonzero].
- apply(returning_root_relink s t tab nodes ni ret);[unfold root_bindings;rewrite <-Z;auto|exact Read|exact Run].
- destruct Cases as [(Z & _)|(V & Cut)];[contradiction|].
assert(Branch:tag p<>bits) by(intro E;rewrite E in Cut;pose proof(proj1(proj2(Ordered n Sub)));lia).
destruct(Ordered p V) as (_ & _ & Children);destruct(Children Branch) as (l & h & Left & _).
rewrite(proj1(insertion_parent_edges s t tab nodes order cap ni nl n p l ret Layout BI BL BN BP ltac:(congruence) Nonzero T Read I L N P Left Run));exact(proj2 Root). }
assert(Binds:forall k,List.In k link_indices ->exists i,has_word s k i /\w2n i<=cap).
{ intros k [<-|[<-|[<-|[<-|Bad]]]];try contradiction;eexists;split;[exact I|exact BI|exact L|exact BL|exact N|exact BN|exact P|exact BP]. }
assert(Header:forall off w,off<88 ->off<>56 ->leaf_table_slot s tab off w ->leaf_table_slot t tab off w).
{ intros off w Small Other Slot;exact(relink_table_field _ _ _ _ _ _ _ _ _ Small Other Layout T Read Slot Binds Run). }
split;[exact Layout|split;[exact Count|]];do 4(split;[apply Header;[reflexivity|discriminate|assumption]|]).
split;[split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Root)|exact Pub]|split;[exact NewTree|]].
intros j J;rewrite(relink_order_frame s t tab nodes order cap ni nl n p ret j Layout BI BL BN BP ltac:(lia) T Read I L N P Run).
destruct(Entries j J) as (i & E & V);exists i;unfold inserted_live;tauto.
Qed.
End Qz576.

Module Qz577.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz53d Qz538 Qz535 Qz51f.
Import Qz53e.
Theorem rollback_tree_transfer {F G} (s:state 64 F)(t:state 64 G) nodes relocated root bits cap live tag:
rollback_tree s nodes root bits cap live tag ->
(forall i off,live i ->off<32 ->
memory t(node_field_word relocated i(n2w off))=memory s(node_field_word nodes i(n2w off)) /\
(memaddrs s(node_field_word nodes i(n2w off)) ->memaddrs t(node_field_word relocated i(n2w off)))) ->
rollback_tree t relocated root bits cap live tag.
Proof.
intros (Tree & Root & B & Parents) Frame.
assert(Field:forall i off w,live i ->off<32 ->valid_field s nodes i off w ->valid_field t relocated i off w).
{ intros i off w L Small (V & D);destruct(Frame i off L Small) as (Eq & Dom);split;[unfold node_link;rewrite Eq;exact V|auto]. }
assert(Read:forall i off,live i ->off<32 ->node_word t relocated i off=node_word s nodes i off).
{ intros i off L Small;unfold node_word;rewrite(proj1(Frame i off L Small));reflexivity. }
split.
- intros i L;destruct(Tree i L) as (Tag & Bound & Edges);split;[apply Field;[exact L|reflexivity|exact Tag]|].
split;[exact Bound|intros Diff];destruct(Edges Diff) as (l & h & Left & Right & Rest).
exists l,h;split;[apply Field;[exact L|reflexivity|exact Left]|split;[apply Field;[exact L|reflexivity|exact Right]|exact Rest]].
- split;[exact Root|split;[exact B|]];intros i L Leaf;destruct(Parents _ L Leaf) as (Pos & Parent).
rewrite(Read i 16 L eq_refl),(Read i 0 L eq_refl);split;[exact Pos|intros Diff].
destruct(Parent Diff) as (P & Internal & Grand);cbv zeta;rewrite(Read _ 0 P eq_refl);auto.
Qed.
End Qz577.

Module Qz578.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qza7 Qz29a Qz4d Qz4c Qz1b Qz60 Qz3c.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz29b Qz19 Qz14f Qz7f Qz46 Qz8c.
Import Qz337 Qz49 Qz61 Qza8.
Lemma nonwrapping_cursor x y:x<dimword 64 ->y<dimword 64 ->(n2w x:word 64)=n2w y ->x=y.
Proof. intros X Y E;apply(f_equal w2n) in E;rewrite !w2n_n2w,!N.mod_small in E by lia;exact E. Qed.
Section ArrayCopy.
Variable blocks:N.
Hypothesis Size:32*blocks+32<dimword 64.
Definition array_copied_words {F} (origin s:state 64 F) src dst count:=
(forall k,k<(4*blocks) ->memory s (src+n2w(8*k))%w=memory origin (src+n2w(8*k))%w) /\
(forall k,k<count ->memory s (dst+n2w(8*k))%w=memory origin (src+n2w(8*k))%w).
Definition disjoint_array_words (src dst:word 64):=forall j k,j<(4*blocks) ->k<(4*blocks) ->
(src+n2w(8*j))%w<>(dst+n2w(8*k))%w.
Lemma array_copy_lane {F} (origin s t:state 64 F) src dst j off:
j+off<(4*blocks) ->disjoint_array_words src dst ->w2n dst+(32*blocks)<dimword 64 ->
has_word s (strlit "src") src ->has_word s (strlit "dst") dst ->has_word s (strlit "i")(n2w(8*j)) ->
array_copied_words origin s src dst (j+off) ->evaluate(copy_lane(8*off),s)=(None,t) ->
has_word t (strlit "src") src /\has_word t (strlit "dst") dst /\has_word t (strlit "i")(n2w(8*j)) /\array_copied_words origin t src dst (j+off+1).
Proof.
intros Small Apart Room Src Dst I [S D] E.
pose proof(copy_address_eval s dst (8*j) (8*off) Dst I) as At;pose proof(copy_source_eval s src (8*j) (8*off) Src I) as Read.
rewrite <-N.mul_add_distr_l in At,Read;destruct(stored_value _ _ _ _ E) as (v & V).
destruct(load_scalar_word _ _ _ _ Read V) as (w & -> & Word).
destruct(stored_word s t _ _ _ _ At V E) as (_ & New & Old).
pose proof(proj1(store_keeps_bindings _ _ _ _ E)) as L;unfold has_word;rewrite L;repeat split;try assumption.
- intros k K;rewrite Old by (apply Apart;lia);exact(S _ K).
- intros k K;destruct(N.eq_dec k (j+off)) as [->|Ne].
+ rewrite New,<-Word;exact(S _ Small).
+ rewrite Old;[apply D;lia|intros Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia].
Qed.
Lemma array_copy_wide_values {F} (origin s t:state 64 F) src dst j:
j+4<=(4*blocks) ->disjoint_array_words src dst ->w2n dst+(32*blocks)<dimword 64 ->
has_word s (strlit "src") src ->has_word s (strlit "dst") dst ->has_word s (strlit "i")(n2w(8*j)) ->
array_copied_words origin s src dst j ->evaluate(wide_copy_body,s)=(None,t) ->array_copied_words origin t src dst (j+4).
Proof.
intros Cap Apart Room S D I Z E;unfold wide_copy_body in E.
let rec stores n := lazymatch type of E with evaluate(Seq(copy_lane ?offset) _,?st)=(None,t)=>
let mid:=fresh "mid" in let Step:=fresh "Step" in let More:=fresh "More" in destruct(seq_done _ _ _ _ E) as (mid & Step & More);clear E;rename More into E;
let Next:=fresh "Next" in assert(Next:array_copied_words origin st src dst (j+n)) by (replace(j+n) with ltac:(lazymatch type of Z with array_copied_words _ _ _ _ ?k=>exact k end) by lia;exact Z);
pose proof(array_copy_lane origin st mid src dst j n ltac:(lia) Apart Room S D I Next Step) as [S' [D' [I' Z']]];clear S D I Z Next Step;rename S' into S,D' into D,I' into I,Z' into Z;
let m:=eval vm_compute in (n+1) in stores m|_=>idtac end in stores 0.
destruct(assignment_state _ _ _ _ E) as (v & _ & ->);replace(j+4) with (j+3+1) by lia;exact Z.
Qed.
Definition array_copy_progress {F} (origin:state 64 F) src dst s:=
has_word s (strlit "src") src /\has_word s (strlit "dst") dst /\exists j,j<=(4*blocks) /\has_word s (strlit "i")(n2w(8*j)) /\array_copied_words origin s src dst j.
Lemma array_copy_step {F} (origin s:state 64 F) src dst x:
x+32<=(32*blocks) ->cursor s (strlit "i")(strlit "n") x (32*blocks) ->array_copy_progress origin src dst s ->
disjoint_array_words src dst ->w2n dst+(32*blocks)<dimword 64 ->
clean_post(wide_block memcpy_parts)s(fun u=>cursor u (strlit "i")(strlit "n")(x+32) (32*blocks) /\array_copy_progress origin src dst u).
Proof.
intros Limit Cur (S & D & j & Small & Index & Words) Apart Room;destruct Cur as (Ix & Len).
assert(Eq:x=8*j) by (apply nonwrapping_cursor;[lia|lia|];unfold has_word in Ix;rewrite Index in Ix;unfold ValWord in Ix;congruence).
pose proof(stores_finish (wide_block memcpy_parts) s eq_refl) as Control.
unfold clean_post;destruct(evaluate(wide_block memcpy_parts,s)) as [[res|] u] eqn:E;[destruct res;trivial || contradiction|].
assert(Advance:has_word u (strlit "i")(n2w(x+32))).
{ pose proof(counter_effect_sound (strlit "i")(wide_block memcpy_parts) 32 eq_refl s (n2w x) Ix) as A;rewrite E in A;rewrite <-word_add_n2w;exact A. }
assert(Keep:forall key w,counter_effect key (wide_block memcpy_parts)=Some 0 ->has_word s key w ->has_word u key w).
{ intros key w Effect Slot;pose proof(counter_effect_sound _ _ _ Effect s w Slot) as K;rewrite E in K;cbn [effect_post] in K;rewrite(proj1 WORD_ADD_0) in K;exact K. }
split;[split;[exact Advance|exact(Keep (strlit "n") _ eq_refl Len)]|split;[exact(Keep (strlit "src") _ eq_refl S)|split;[exact(Keep (strlit "dst") _ eq_refl D)|exists(j+4);split;[lia|split]]]].
- replace(8*(j+4)) with (x+32) by lia;exact Advance.
- rewrite actual_wide_copy in E;exact(array_copy_wide_values origin s u src dst j ltac:(lia) Apart Room S D Index Words E).
Qed.
Lemma array_copy_passes {F} (origin s:state 64 F) src dst:
cursor s (strlit "i")(strlit "n") 0 (32*blocks) ->array_copy_progress origin src dst s ->disjoint_array_words src dst ->w2n dst+(32*blocks)<dimword 64 ->
clean_post(Seq(chunk(strlit "i")(strlit "n")32(wide_block memcpy_parts))
(chunk(strlit "i")(strlit "n")8(word_block memcpy_parts)))s
(fun u=>cursor u (strlit "i")(strlit "n") (32*blocks) (32*blocks) /\array_copied_words origin u src dst (4*blocks)).
Proof.
intros C Start Apart Room;apply clean_sequence;eapply clean_mono.
- exact(chunk_footprint _ _ 32 (wide_block memcpy_parts) (32*blocks) (array_copy_progress origin src dst) (fun st H=>H)
ltac:(lia) ltac:(lia) (fun x st Cap Cur Z=>array_copy_step _ _ _ _ _ Cap Cur Z Apart Room) 0 s ltac:(lia) C Start).
- intros u [End (_ & _ & j & Small & I & Z)].
assert(EndEq:chunk_end 0 (32*blocks)32=32*blocks).
{ unfold chunk_end,chunk_count;rewrite N.sub_0_r,N.add_0_l,(N.mul_comm 32 blocks),N.div_mul by lia;lia. }
rewrite EndEq in End;change(cursor u (strlit "i")(strlit "n") (32*blocks) (32*blocks)) in End.
assert(J:(32*blocks)=8*j) by (apply nonwrapping_cursor;[lia|lia|];pose proof(proj1 End) as V;unfold has_word in V;rewrite I in V;unfold ValWord in V;congruence).
unfold clean_post;assert(Skip:evaluate(chunk(strlit "i")(strlit "n")8(word_block memcpy_parts),u)=(None,u)).
{ apply skipped_loop;rewrite(chunk_guard_eval u _ _ 8 true (32*blocks) (32*blocks) End ltac:(lia) ltac:(lia) ltac:(discriminate));destruct(N.leb_spec ((32*blocks)+8)(32*blocks));[lia|reflexivity]. }
rewrite Skip;split;[exact End|replace (4*blocks) with j by lia;exact Z].
Qed.
Theorem aligned_array_copy {F} (s t:state 64 F) src dst v:
has_word s (strlit "src") src ->has_word s (strlit "dst") dst ->has_word s (strlit "n")(n2w (32*blocks)) ->
aligned 3 src ->aligned 3 dst ->disjoint_array_words src dst ->w2n dst+(32*blocks)<dimword 64 ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return v),t) ->array_copied_words s t src dst (4*blocks).
Proof.
intros S D N As Ad Apart Room E;change(function_body guestFn_memcpy) with (scan_program(strlit "i")(strlit "n") memcpy_parts) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (v0 & u & [= <-] & Body & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s) in Body.
assert(C:cursor entry (strlit "i")(strlit "n") 0 (32*blocks)) by (unfold cursor,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Dst:has_word entry (strlit "dst") dst) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Src:has_word entry (strlit "src") src) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
assert(Start:array_copy_progress s src dst entry) by (split;[exact Src|split;[exact Dst|exists 0;split;[lia|split;[exact(proj1 C)|split;[reflexivity|intros j J;lia]]]]]).
pose proof(array_copy_passes s entry src dst C Start Apart Room) as Pass.
destruct(after_clean (If (alignment_test memcpy_parts)(Seq(chunk(strlit "i")(strlit "n")32(wide_block memcpy_parts))(chunk(strlit "i")(strlit "n")8(word_block memcpy_parts))) panLang.Skip)
_ entry _ _ (fun u=>cursor u (strlit "i")(strlit "n") (32*blocks) (32*blocks) /\array_copied_words s u src dst (4*blocks))
ltac:(unfold clean_post;rewrite take_true;[exact Pass|exact(aligned_copy_test entry src dst Src Dst As Ad)]) Body) as (mid & [Cur Data] & Tail).
unfold scan_suffix in Tail;do 2(rewrite (evaluate_eqn (Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail;
match type of Tail with context[evaluate(?lp,mid)]=>let Sk:=fresh in assert(Sk:evaluate(lp,mid)=(None,mid)) by
(apply skipped_loop;first[rewrite(chunk_guard_eval mid _ _ 8 true (32*blocks) (32*blocks) Cur ltac:(lia) ltac:(lia) ltac:(discriminate))|
rewrite(chunk_guard_eval mid _ _ 1 false (32*blocks) (32*blocks) Cur ltac:(lia) ltac:(lia) ltac:(reflexivity))];repeat match goal with |-context[?a<=??b]=>destruct(N.leb_spec a b);[lia|] | |-context[?a<??b]=>destruct(N.ltb_spec a b);[lia|] end;reflexivity);rewrite Sk in Tail end).
rewrite evaluate_eqn in Tail;cbn [result_expr memcpy_parts recover_scan guestFn_memcpy body evaluate_body eval] in Tail.
destruct (_<=?_) in Tail;[injection Tail as <- <-;exact Data|discriminate Tail].
Qed.
End ArrayCopy.
End Qz578.

Module Qz579.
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
Import alignment.
Import Qz46 Qz578 Qz535.
Lemma array_field_address base (idx:word 64) lane:
node_field_word base idx(n2w(8*lane))=(base+n2w(8*(4*w2n idx+lane)))%w.
Proof.
unfold node_field_word;rewrite <-(n2w_w2n idx) at 1;rewrite word_mul_n2w,word_add_n2w;f_equal;f_equal;lia.
Qed.
Lemma disjoint_node_array_words blocks src dst:
w2n src+32*blocks<=w2n dst ->w2n dst+32*blocks<dimword 64 ->
disjoint_array_words blocks src dst.
Proof.
intros Before Room j k J K Same;apply(f_equal w2n) in Same;rewrite !frame_slot_offset in Same by lia;lia.
Qed.
End Qz579.

Module Qz57a.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz17f.
Import Qz185.
Import Qz555 Qz521.
Import alignment.
Lemma relocation_memory_below {F} key off width q cap stride d (s t:state 64 F) tab heap ret:
key<>strlit "t" -> key<>strlit "stride" -> key<>strlit "ncap" -> key<>strlit "nodecap" ->
off<88 -> (forall s:state 64 F,growth_locals s cap stride -> eval s width=Some(ValWord(n2w d))) ->
(2*cap+1)*d<dimword 64 -> (cap+1)*d+32<dimword 64 ->
growth_stage_entry s tab heap cap stride ->
evaluate(grow_stage key off width q,s)=(Some(panSem.Return ret),t) ->
exists next (w fin:state 64 F), growth_stage_entry w tab next cap stride /\ w2n heap+(2*cap+1)*d<=w2n next /\
gas_cell w tab off=panSem.Word heap /\ aligned 3 next /\ (forall cell,w2n cell+8<=w2n heap ->cell<>(tab+n2w off)%w ->memory w cell=memory s cell) /\
evaluate(q,w)=(Some(panSem.Return ret),fin) /\ memory fin=memory t.
Proof.
intros Kt Ks Kn Kc Off Width Large Small (Code & T & Loc & N & Hp & Below & Limit) E.
destruct (heap_bind_exact_next key _ _ s t heap _ ret Code Hp Limit (growth_amount_named _ _ _ _ _ N (Width _ Loc)) E)
as (u & fin & next & Exact & Lu & Mu & Cu & Hu & Space & Lim & Run & Result).
assert (U:has_word u (strlit "t") tab /\ growth_locals u cap stride /\ has_word u (strlit "ncap") (n2w(2*cap)) /\ has_word u key heap).
{ destruct Loc as (Old & Str);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;repeat split;repeat match goal with |-context[if decide ?P then _ else _]=>destruct (decide P) end;congruence. }
destruct U as (Tu & Locu & Nu & Dest).
destruct (seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large) in Space.
assert (Room:w2n heap+(cap+1)*d<=dimword 64) by (pose proof(w2n_lt next);nia).
destruct (copy_call_range u v (Var Local key) (table_arg off) _ heap ((cap+1)*d) Cu Dest (grow_amount_eval _ _ _ _ (proj1 Locu) (Width _ Locu)) Small Room Copy) as (Lv & Outside).
assert (Gv:globals v=globals u) by exact(globals_check_sound _ copy_globals_env (copy_call _ _ _) eq_refl u v _ Cu Copy).
assert (Tv:has_word v (strlit "t") tab) by (unfold has_word;rewrite Lv;exact Tu).
assert (Dv:has_word v key heap) by (unfold has_word;rewrite Lv;exact Dest).
destruct (return_after_store _ _ _ _ _ _ Tail) as (w & Put & End).
destruct (stored_word _ _ _ (Var Local key) _ _ (increment_eval v _ _ (n2w off) Tv) Dv Put) as (_ & Slot & Other).
destruct (store_keeps_bindings _ _ _ _ Put) as (Lw & Gw).
assert (Tw:has_word w (strlit "t") tab) by (unfold has_word;rewrite Lw;exact Tv).
assert (Locw:growth_locals w cap stride) by (unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu).
assert (Nw:has_word w (strlit "ncap") (n2w(2*cap))) by (unfold has_word;rewrite Lw,Lv;exact Nu).
assert (Hw:heap_ptr_at w next) by (unfold heap_ptr_at;rewrite Gw,Gv;exact Hu).
assert (Cw:code w=guest_table) by (rewrite (evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu).
exists next,w,fin;split;[unfold growth_stage_entry;repeat first [assumption|solve [lia]|split]|].
split;[exact Space|split;[exact Slot|split;[rewrite Exact;apply aligned_align|split;[|auto]]]].
intros cell Low Diff;rewrite Other by exact Diff;rewrite Outside by(left;exact Low);rewrite Mu;reflexivity.
Qed.
End Qz57a.

Module Qz57b.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz17f.
Import Qz185.
Import alignment.
Import Qz555 Qz535 Qz579 Qz337.
Lemma copied_table_source {F} (s t:state 64 F) de ne tab off old:
has_word s(strlit "t")tab ->gas_cell s tab off=Word old ->
evaluate(copy_call de(table_arg off)ne,s)=(None,t) ->eval s(table_arg off)=Some(ValWord old).
Proof.
intros T Cell Run;destruct(ordinary_call_exit _ _ _ _ _ Run I) as (vs & pc & ls & sh & rv & u & Args & _).
cbn [extra.OPT_MMAP] in Args;destruct(eval s de) as [destv|];[|discriminate Args];destruct(eval s(table_arg off)) as [v|] eqn:Read;[|discriminate Args].
destruct(load_scalar_word s _ _ _ (increment_eval s _ tab (n2w off) T) Read) as (w & -> & M).
unfold gas_cell in Cell;rewrite Cell in M;injection M as <-;reflexivity.
Qed.
End Qz57b.

Module Qz57c.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz17f.
Import Qz185.
Import alignment.
Import Qz555 Qz535 Qz579 Qz337.
Import Qz157 Qz57a Qz57b.
Lemma grow_finish_outside {F} (s t:state 64 F) tab cap ret:
has_word s(strlit "t")tab ->has_word s(strlit "ncap")(n2w(2*cap)) ->
evaluate(grow_finish,s)=(Some(panSem.Return ret),t) ->
forall cell,cell<>(tab+n2w 16)%w ->cell<>(tab+n2w 80)%w ->memory t cell=memory s cell.
Proof.
intros T N E cell Dist16 Dist80.
destruct (return_after_store _ _ _ _ _ _ E) as (u & First & Tail).
destruct (stored_value _ _ _ _ First) as (v & V).
assert (Word:exists w,v=ValWord w).
{ cbn [eval extra.OPT_MMAP] in V;destruct (eval s (table_arg 16)) as [[[w]| | ]|];try discriminate V;injection V as <-;eauto. }
destruct Word as (w & ->).
destruct (stored_word _ _ _ _ _ _ (increment_eval _ _ _ (n2w 16) T) V First) as (_ & _ & Other1).
destruct (store_keeps_bindings _ _ _ _ First) as (Lu & _).
assert (Tu:has_word u (strlit "t") tab) by (unfold has_word;rewrite Lu;exact T).
assert (Nu:has_word u (strlit "ncap") (n2w(2*cap))) by (unfold has_word;rewrite Lu;exact N).
destruct (return_after_store _ _ _ _ _ _ Tail) as (z & Put & Ret).
destruct (stored_word _ _ _ (Var Local (strlit "ncap")) _ _ (increment_eval _ _ _ (n2w 80) Tu) Nu Put) as (_ & Stored & Other2).
rewrite(return_zero_state _ _ _ Ret);change(memory z cell=memory s cell);rewrite Other2,Other1 by assumption;reflexivity.
Qed.
Lemma node_lane_bounds base (idx:word 64) lane cap:
w2n idx<=cap ->lane<4 ->w2n base+32*(cap+1)<dimword 64 ->
w2n base<=w2n(node_field_word base idx(n2w(8*lane))) /\w2n(node_field_word base idx(n2w(8*lane)))+8<=w2n base+32*(cap+1).
Proof. intros Ix L Room;rewrite array_field_address,frame_slot_offset by lia;lia. Qed.
End Qz57c.

Module Qz57d.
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
Import Qz154 Qz18 Qzdb Qz4c Qz131.
Import asm.
Import Qz155 Qz14e Qz4d Qzd8.
Import Qz156 Qz3d.
Import Qz157.
Import Qz159.
Import Qz169.
Import Qz158 Qz17 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.
Import alignment.
Import Qz578.
Import Qz150.
Import Qz1 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz17f.
Import Qz185.
Import Qz555 Qz535 Qz579 Qz337.
Import Qz157 Qz57a Qz57b.
Import Qzd8 Qz57c.
Import Qz536.
Open Scope N_scope.
Local Opaque guest_table evaluate.
Import Qz579 Qz57b Qz578 Qz150 Qz15f.
Theorem copied_node_cells {F} (s t:state 64 F) src dst blocks v:
32*blocks+32<dimword 64 ->has_word s(strlit "src")src ->has_word s(strlit "dst")dst ->has_word s(strlit "n")(n2w(32*blocks)) ->
aligned 3 src ->aligned 3 dst ->w2n src+32*blocks<=w2n dst ->w2n dst+32*blocks<dimword 64 ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return v),t) ->
forall i lane,w2n i<blocks ->lane<4 ->memory t(node_field_word dst i(n2w(8*lane)))=memory s(node_field_word src i(n2w(8*lane))).
Proof.
intros Size S D N As Ad Apart Room Run i lane I L.
destruct(aligned_array_copy blocks Size s t src dst v S D N As Ad (disjoint_node_array_words blocks src dst Apart Room) Room Run) as (_ & Target).
rewrite !array_field_address,Target by lia;reflexivity.
Qed.

Lemma node_cells_copy_call {F} (s t:state 64 F) de se ne src dst blocks:
code s=guest_table ->eval s de=Some(ValWord dst) ->eval s se=Some(ValWord src) ->
eval s ne=Some(ValWord(n2w(32*blocks))) ->32*blocks+32<dimword 64 ->
aligned 3 src ->aligned 3 dst ->w2n src+32*blocks<=w2n dst ->w2n dst+32*blocks<dimword 64 ->
evaluate(copy_call de se ne,s)=(None,t) ->
forall i lane,w2n i<blocks ->lane<4 ->memory t(node_field_word dst i(n2w(8*lane)))=memory s(node_field_word src i(n2w(8*lane))).
Proof.
intros C D S N Size As Ad Apart Room Run;destruct(ordinary_call_exit _ _ _ _ _ Run I) as (vs & pc & ls & sh & rv & u & Args & L & Call & _ & ->).
cbn [extra.OPT_MMAP] in Args;rewrite D,S,N in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,(proj2 scan_code_lookup) in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in Call;exact(copied_node_cells entry u src dst blocks rv Size eq_refl eq_refl eq_refl As Ad Apart Room Call) end.
Qed.

Lemma node_relocation_cells {F} (s t:state 64 F) tab heap old cap stride q ret:
growth_stage_entry s tab heap cap stride ->gas_cell s tab 40=Word old ->
aligned 3 old ->aligned 3 heap ->w2n old+32*(cap+1)<=w2n heap ->
(2*cap+1)*32<dimword 64 ->(cap+1)*32+32<dimword 64 ->
evaluate(grow_stage(strlit "nodes")40(panLang.Const(n2w 32))q,s)=(Some(panSem.Return ret),t) ->
exists (w fin:state 64 F) next,growth_stage_entry w tab next cap stride /\w2n heap+(2*cap+1)*32<=w2n next /\gas_cell w tab 40=Word heap /\evaluate(q,w)=(Some(panSem.Return ret),fin) /\memory fin=memory t /\
forall i lane,w2n i<=cap ->lane<4 ->memory w(node_field_word heap i(n2w(8*lane)))=memory s(node_field_word old i(n2w(8*lane))).
Proof.
intros (Code & T & Loc & N & Hp & Below & Limit) Old As Ad Apart Large Small E.
destruct(heap_bind_frames (strlit "nodes") _ _ s t heap _ ret Code Hp Limit (growth_amount_named _ _ _ _ _ N (eq_refl:eval s(panLang.Const(n2w 32))=Some(ValWord(n2w 32)))) E)
as (u & fin & next & Lu & Mu & Cu & Hu & Space & Lim & Run & Result & _).
assert(Tu:has_word u(strlit "t")tab) by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;exact T).
assert(Locu:growth_locals u cap stride) by(destruct Loc as (I & K);unfold growth_locals,has_word in *;rewrite Lu,!FLOOKUP_UPDATE;auto).
assert(Dest:has_word u(strlit "nodes")heap) by(unfold has_word;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (copy_call _ _ _) eq_refl) Run) as (v & Copy & Tail).
rewrite w2n_n2w,(N.mod_small _ _ Large) in Space.
assert(Room:w2n heap+32*(cap+1)<dimword 64) by(pose proof(w2n_lt next);lia).
assert(Source:eval u(table_arg 40)=Some(ValWord old)) by(eapply copied_table_source;[exact Tu|unfold gas_cell;rewrite Mu;exact Old|exact Copy]).
pose proof(grow_amount_eval u _ cap 32 (proj1 Locu) (eq_refl:eval u(panLang.Const(n2w 32))=Some(ValWord(n2w 32)))) as Bytes.
rewrite N.mul_comm in Bytes.
pose proof(node_cells_copy_call u v (Var Local(strlit "nodes")) _ _ old heap (cap+1) Cu Dest Source Bytes ltac:(lia) As Ad Apart Room Copy) as Moved.
pose proof(proj1(discard_done _ _ _ _ Copy)) as Lv.
assert(Tv:has_word v(strlit "t")tab) by(unfold has_word;rewrite Lv;exact Tu).
assert(Dv:has_word v(strlit "nodes")heap) by(unfold has_word;rewrite Lv;exact Dest).
destruct(return_after_store _ _ _ _ _ _ Tail) as (w & Put & End).
destruct(stored_word _ _ _ (Var Local(strlit "nodes")) _ _ (increment_eval v _ _ (n2w 40) Tv) Dv Put) as (_ & Slot & Other).
assert(Global:globals v=globals u) by exact(globals_check_sound _ copy_globals_env (copy_call _ _ _) eq_refl u v _ Cu Copy).
destruct(store_keeps_bindings _ _ _ _ Put) as (Lw & Gw).
assert(Ew:growth_stage_entry w tab next cap stride).
{ unfold growth_stage_entry;split;[rewrite(evaluate_code_invariant _ _ _ _ Put),(evaluate_code_invariant _ _ _ _ Copy);exact Cu|].
split;[unfold has_word;rewrite Lw;exact Tv|split;[unfold growth_locals,has_word in *;rewrite Lw,Lv;exact Locu|]].
split;[unfold has_word;rewrite Lw,Lv,Lu,FLOOKUP_UPDATE;exact N|split;[unfold heap_ptr_at;rewrite Gw,Global;exact Hu|split;lia]]. }
exists w,fin,next;split;[exact Ew|split;[exact Space|]];split;[exact Slot|split;[exact End|split;[exact Result|]]].
intros i lane Ix L;rewrite Other.
- specialize(Moved i lane ltac:(lia) L);rewrite Mu in Moved;exact Moved.
- intro Eq;apply(f_equal w2n) in Eq;rewrite array_field_address,!frame_slot_offset in Eq by lia;lia.
Qed.

Theorem grown_array_retains_cells {F} (s t:state 64 F) tab heap old cap stride ret:
growth_stage_entry s tab heap cap stride ->gas_cell s tab 40=Word old ->aligned 3 old ->
w2n tab+88<=w2n old ->w2n old+32*(cap+1)<=w2n heap ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
evaluate(grow_arrays,s)=(Some(panSem.Return ret),t) ->
exists nodes,gas_cell t tab 40=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall idx lane,w2n idx<=cap ->lane<4 ->memory t(node_field_word nodes idx(n2w(8*lane)))=memory s(node_field_word old idx(n2w(8*lane))).
Proof.
intros Entry Old Align Low End Fit Large Run;unfold grow_arrays in Run.
pose proof Entry as (_ & _ & _ & _ & _ & Before & Limit).
destruct(relocation_memory_below (strlit "keys") 32 (Var Local(strlit "stride")) _ cap stride stride s t tab heap ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>proj2 Loc)
(Large stride ltac:(auto)) (Fit stride ltac:(auto)) Entry Run) as (nodes & w & fin & Ew & KeyRoom & _ & AlignNew & KeepK & R1 & F1).
assert(Hdr:gas_cell w tab 40=Word old).
{ unfold gas_cell;rewrite KeepK;[exact Old|rewrite frame_slot_offset by(pose proof(w2n_lt heap);lia);lia|frame_offsets]. }
destruct(node_relocation_cells w fin tab nodes old cap stride _ ret Ew Hdr Align AlignNew ltac:(lia)
(Large 32 ltac:(auto)) (Fit 32 ltac:(auto)) R1) as (x & z & order & Ex & NodeRoom & Ptr & R2 & F2 & Copied).
destruct(relocation_memory_below (strlit "order") 48 (panLang.Const(n2w 8)) _ cap stride 8 x z tab order ret
ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(lia) (fun u Loc=>eq_refl)
(Large 8 ltac:(auto)) (Fit 8 ltac:(auto)) Ex R2) as (stop & y & last & Ey & OrderRoom & _ & _ & KeepO & R3 & F3).
destruct Ey as (_ & Ty & _ & Ny & _ & _ & _).
pose proof(grow_finish_outside y last tab cap ret Ty Ny R3) as Finish.
assert(BelowOrder:w2n tab+88<=w2n order) by lia.
exists nodes;split.
- unfold gas_cell;rewrite <-F1,<-F2,<-F3,Finish,KeepO;try frame_offsets;[exact Ptr|rewrite frame_slot_offset by(pose proof(w2n_lt order);lia);lia].
- split;[exact AlignNew|split;[lia|]];intros idx lane I L.
pose proof(node_lane_bounds old idx lane cap I L ltac:(pose proof(w2n_lt heap);lia)) as (OldLow & OldHigh).
pose proof(node_lane_bounds nodes idx lane cap I L ltac:(pose proof(w2n_lt order);lia)) as (NewLow & NewHigh).
assert(Header:forall (f:N),f<=80 ->w2n(tab+n2w f)%w=w2n tab+f) by(intros;apply frame_slot_offset;pose proof(w2n_lt old);lia).
specialize(Copied idx lane I L);rewrite <-F1,<-F2,<-F3,Finish,KeepO;
try solve[lia|intro E;apply(f_equal w2n) in E;rewrite Header in E by lia;lia].
rewrite Copied,KeepK;[reflexivity|lia|intro E;apply(f_equal w2n) in E;rewrite Header in E by lia;lia].
Qed.

Theorem grown_table_preserves_node_cells {F} (s t:state 64 F) tab heap old cap stride ret:
code s=guest_table -> has_word s (strlit "t") tab -> heap_ptr_at s heap ->
w2n tab+88<=w2n heap -> w2n heap<=w2n heap_limit ->
memaddrs s (tab+n2w 80)%w -> gas_cell s tab 80=panSem.Word(n2w cap) ->
memaddrs s (tab+n2w 8)%w -> gas_cell s tab 8=panSem.Word(n2w stride) ->
gas_cell s tab 40=Word old ->aligned 3 old ->w2n tab+88<=w2n old ->w2n old+32*(cap+1)<=w2n heap ->
growth_fits cap stride -> allocated_growth_fits cap stride ->
evaluate(function_body guestFn_htab_grow,s)=(Some(panSem.Return ret),t) -> exists nodes,gas_cell t tab 40=Word nodes /\aligned 3 nodes /\w2n heap<=w2n nodes /\
forall idx lane,w2n idx<=cap ->lane<4 ->memory t(node_field_word nodes idx(n2w(8*lane)))=memory s(node_field_word old idx(n2w(8*lane))).
Proof.
intros Code T Hp Low Lim D C Ds S Old Align OldLow OldEnd Fits Large E.
rewrite grow_shape in E;destruct (returned_decl _ _ _ _ _ _ _ E) as (oldcap & z & R & Body & ->).
rewrite (header_read_at _ _ _ _ T D C) in R;injection R as <-.
destruct (returned_decl _ _ _ _ _ _ _ Body) as (v & u & V & Tail & ->).
cbn [grow_double eval extra.OPT_MMAP set_var set_locals locals] in V;rewrite FLOOKUP_UPDATE in V.
change (Some(ValWord((n2w cap:word 64)*n2w 2)%w)=Some v) in V;rewrite word_mul_n2w,N.mul_comm in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set (pre:=st) in * end.
assert (Tp:has_word pre (strlit "t") tab) by (unfold pre,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (returned_decl _ _ _ _ _ _ _ Tail) as (v & last & R & End & ->).
rewrite (header_read_at pre tab 8 _ Tp Ds S) in R;injection R as <-.
lazymatch type of End with evaluate(_,?st)=_=>apply (grown_array_retains_cells st last tab heap old cap stride ret);[|exact Old|exact Align|exact OldLow|exact OldEnd|exact Fits|exact Large|exact End] end.
unfold growth_stage_entry;repeat first [assumption|exact Code|exact Hp|split];unfold has_word,pre;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End Qz57d.

Module Qz57e.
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
Import Qz3 Qz1 Qz5 Qz63 Qzc Qz10 Qz160 Qz17b Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb Qz7f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz162 Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz15f Qz15b Qz64 Qz159 Qz1b Qze5 Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz161 Qz154 Qz50.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Parameters.
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz53d Qz538 Qz535 Qz51f.
Import Qz53e.
Theorem rollback_tree_lane_transfer {F G} (s:state 64 F)(t:state 64 G) nodes relocated root bits cap live tag:
rollback_tree s nodes root bits cap live tag ->
(forall i off,live i ->List.In off [0;8;16;24] ->
memory t(node_field_word relocated i(n2w off))=memory s(node_field_word nodes i(n2w off)) /\
(memaddrs s(node_field_word nodes i(n2w off)) ->memaddrs t(node_field_word relocated i(n2w off)))) ->
rollback_tree t relocated root bits cap live tag.
Proof.
intros (Tree & Root & B & Parents) Frame.
assert(Field:forall i off w,live i ->List.In off [0;8;16;24] ->valid_field s nodes i off w ->valid_field t relocated i off w).
{ intros i off w L Small (V & D);destruct(Frame i off L Small) as (Eq & Dom);split;[unfold node_link;rewrite Eq;exact V|auto]. }
assert(Read:forall i off,live i ->List.In off [0;8;16;24] ->node_word t relocated i off=node_word s nodes i off).
{ intros i off L Small;unfold node_word;rewrite(proj1(Frame i off L Small));reflexivity. }
split.
- intros i L;destruct(Tree i L) as (Tag & Bound & Edges);split;[apply Field;[exact L|cbn;auto|exact Tag]|].
split;[exact Bound|intros Diff];destruct(Edges Diff) as (l & h & Left & Right & Rest).
exists l,h;split;[apply Field;[exact L|cbn;auto|exact Left]|split;[apply Field;[exact L|cbn;auto|exact Right]|exact Rest]].
- split;[exact Root|split;[exact B|]];intros i L Leaf;destruct(Parents _ L Leaf) as (Pos & Parent).
rewrite(Read i 16 L ltac:(cbn;auto)),(Read i 0 L ltac:(cbn;auto));split;[exact Pos|intros Diff].
destruct(Parent Diff) as (P & Internal & Grand);cbv zeta;rewrite(Read _ 0 P ltac:(cbn;auto));auto.
Qed.
End Qz57e.

Module Qz57f.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qza7 Qz29a Qz4d Qz4c Qz1b Qz60 Qz3c.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz29b Qz19 Qz14f Qz7f Qz46 Qz8c.
Import Qz337 Qz49 Qz61 Qza8.
Import Qz578.
Section SlotCopy.
Variable blocks:N.
Hypothesis Size:8*blocks+32<dimword 64.
Definition slot_copied_words {F} (origin s:state 64 F) src dst count:=
(forall k,k<(blocks) ->memory s (src+n2w(8*k))%w=memory origin (src+n2w(8*k))%w) /\
(forall k,k<count ->memory s (dst+n2w(8*k))%w=memory origin (src+n2w(8*k))%w).
Definition disjoint_slot_words (src dst:word 64):=forall j k,j<(blocks) ->k<(blocks) ->
(src+n2w(8*j))%w<>(dst+n2w(8*k))%w.
Lemma slot_copy_lane {F} (origin s t:state 64 F) src dst j off:
j+off<(blocks) ->disjoint_slot_words src dst ->w2n dst+(8*blocks)<dimword 64 ->
has_word s (strlit "src") src ->has_word s (strlit "dst") dst ->has_word s (strlit "i")(n2w(8*j)) ->
slot_copied_words origin s src dst (j+off) ->evaluate(copy_lane(8*off),s)=(None,t) ->
has_word t (strlit "src") src /\has_word t (strlit "dst") dst /\has_word t (strlit "i")(n2w(8*j)) /\slot_copied_words origin t src dst (j+off+1).
Proof.
intros Small Apart Room Src Dst I [S D] E.
pose proof(copy_address_eval s dst (8*j) (8*off) Dst I) as At;pose proof(copy_source_eval s src (8*j) (8*off) Src I) as Read.
rewrite <-N.mul_add_distr_l in At,Read;destruct(stored_value _ _ _ _ E) as (v & V).
destruct(load_scalar_word _ _ _ _ Read V) as (w & -> & Word).
destruct(stored_word s t _ _ _ _ At V E) as (_ & New & Old).
pose proof(proj1(store_keeps_bindings _ _ _ _ E)) as L;unfold has_word;rewrite L;repeat split;try assumption.
- intros k K;rewrite Old by (apply Apart;lia);exact(S _ K).
- intros k K;destruct(N.eq_dec k (j+off)) as [->|Ne].
+ rewrite New,<-Word;exact(S _ Small).
+ rewrite Old;[apply D;lia|intros Eq;apply(f_equal w2n) in Eq;rewrite !frame_slot_offset in Eq by lia;lia].
Qed.
Lemma slot_copy_wide_values {F} (origin s t:state 64 F) src dst j:
j+4<=(blocks) ->disjoint_slot_words src dst ->w2n dst+(8*blocks)<dimword 64 ->
has_word s (strlit "src") src ->has_word s (strlit "dst") dst ->has_word s (strlit "i")(n2w(8*j)) ->
slot_copied_words origin s src dst j ->evaluate(wide_copy_body,s)=(None,t) ->slot_copied_words origin t src dst (j+4).
Proof.
intros Cap Apart Room S D I Z E;unfold wide_copy_body in E.
let rec stores n := lazymatch type of E with evaluate(Seq(copy_lane ?offset) _,?st)=(None,t)=>
let mid:=fresh "mid" in let Step:=fresh "Step" in let More:=fresh "More" in destruct(seq_done _ _ _ _ E) as (mid & Step & More);clear E;rename More into E;
let Next:=fresh "Next" in assert(Next:slot_copied_words origin st src dst (j+n)) by (replace(j+n) with ltac:(lazymatch type of Z with slot_copied_words _ _ _ _ ?k=>exact k end) by lia;exact Z);
pose proof(slot_copy_lane origin st mid src dst j n ltac:(lia) Apart Room S D I Next Step) as [S' [D' [I' Z']]];clear S D I Z Next Step;rename S' into S,D' into D,I' into I,Z' into Z;
let m:=eval vm_compute in (n+1) in stores m|_=>idtac end in stores 0.
destruct(assignment_state _ _ _ _ E) as (v & _ & ->);replace(j+4) with (j+3+1) by lia;exact Z.
Qed.
Definition slot_copy_progress {F} (origin:state 64 F) src dst s:=
has_word s (strlit "src") src /\has_word s (strlit "dst") dst /\exists j,j<=(blocks) /\has_word s (strlit "i")(n2w(8*j)) /\slot_copied_words origin s src dst j.
Lemma slot_copy_step {F} (origin s:state 64 F) src dst x:
x+32<=(8*blocks) ->cursor s (strlit "i")(strlit "n") x (8*blocks) ->slot_copy_progress origin src dst s ->
disjoint_slot_words src dst ->w2n dst+(8*blocks)<dimword 64 ->
clean_post(wide_block memcpy_parts)s(fun u=>cursor u (strlit "i")(strlit "n")(x+32) (8*blocks) /\slot_copy_progress origin src dst u).
Proof.
intros Limit Cur (S & D & j & Small & Index & Words) Apart Room;destruct Cur as (Ix & Len).
assert(Eq:x=8*j) by (apply nonwrapping_cursor;[lia|lia|];unfold has_word in Ix;rewrite Index in Ix;unfold ValWord in Ix;congruence).
pose proof(stores_finish (wide_block memcpy_parts) s eq_refl) as Control.
unfold clean_post;destruct(evaluate(wide_block memcpy_parts,s)) as [[res|] u] eqn:E;[destruct res;trivial || contradiction|].
assert(Advance:has_word u (strlit "i")(n2w(x+32))).
{ pose proof(counter_effect_sound (strlit "i")(wide_block memcpy_parts) 32 eq_refl s (n2w x) Ix) as A;rewrite E in A;rewrite <-word_add_n2w;exact A. }
assert(Keep:forall key w,counter_effect key (wide_block memcpy_parts)=Some 0 ->has_word s key w ->has_word u key w).
{ intros key w Effect Slot;pose proof(counter_effect_sound _ _ _ Effect s w Slot) as K;rewrite E in K;cbn [effect_post] in K;rewrite(proj1 WORD_ADD_0) in K;exact K. }
split;[split;[exact Advance|exact(Keep (strlit "n") _ eq_refl Len)]|split;[exact(Keep (strlit "src") _ eq_refl S)|split;[exact(Keep (strlit "dst") _ eq_refl D)|exists(j+4);split;[lia|split]]]].
- replace(8*(j+4)) with (x+32) by lia;exact Advance.
- rewrite actual_wide_copy in E;exact(slot_copy_wide_values origin s u src dst j ltac:(lia) Apart Room S D Index Words E).
Qed.
Lemma slot_copy_last_step {F} (origin s:state 64 F) src dst x:
x+8<=(8*blocks) ->cursor s (strlit "i")(strlit "n") x (8*blocks) ->slot_copy_progress origin src dst s ->
disjoint_slot_words src dst ->w2n dst+(8*blocks)<dimword 64 ->
clean_post(word_block memcpy_parts)s(fun u=>cursor u (strlit "i")(strlit "n")(x+8) (8*blocks) /\slot_copy_progress origin src dst u).
Proof.
intros Limit Cur (S & D & j & Small & Index & Words) Apart Room;destruct Cur as (Ix & Len).
assert(Eq:x=8*j) by (apply nonwrapping_cursor;[lia|lia|];unfold has_word in Ix;rewrite Index in Ix;unfold ValWord in Ix;congruence).
pose proof(stores_finish (word_block memcpy_parts) s eq_refl) as Control.
unfold clean_post;destruct(evaluate(word_block memcpy_parts,s)) as [[res|] u] eqn:E;[destruct res;trivial || contradiction|].
assert(Advance:has_word u (strlit "i")(n2w(x+8))).
{ pose proof(counter_effect_sound (strlit "i")(word_block memcpy_parts) 8 eq_refl s (n2w x) Ix) as A;rewrite E in A;rewrite <-word_add_n2w;exact A. }
assert(Keep:forall key w,counter_effect key (word_block memcpy_parts)=Some 0 ->has_word s key w ->has_word u key w).
{ intros key w Effect Slot;pose proof(counter_effect_sound _ _ _ Effect s w Slot) as K;rewrite E in K;cbn [effect_post] in K;rewrite(proj1 WORD_ADD_0) in K;exact K. }
split;[split;[exact Advance|exact(Keep (strlit "n") _ eq_refl Len)]|split;[exact(Keep (strlit "src") _ eq_refl S)|split;[exact(Keep (strlit "dst") _ eq_refl D)|exists(j+1);split;[lia|split]]]].
- replace(8*(j+1)) with (x+8) by lia;exact Advance.
- change(evaluate(Seq(copy_lane 0)(Assign Local(strlit "i")(increment(strlit "i")(n2w 8))),s)=(None,u)) in E.
destruct(seq_done _ _ _ _ E) as (v & Put & End);destruct(assignment_state _ _ _ _ End) as (w & _ & ->).
destruct(slot_copy_lane origin s v src dst j 0 ltac:(lia) Apart Room S D Index ltac:(rewrite N.add_0_r;exact Words) Put) as (_ & _ & _ & New).
now rewrite N.add_0_r in New.
Qed.
Lemma slot_copy_passes {F} (origin s:state 64 F) src dst:
cursor s (strlit "i")(strlit "n") 0 (8*blocks) ->slot_copy_progress origin src dst s ->disjoint_slot_words src dst ->w2n dst+(8*blocks)<dimword 64 ->
clean_post(Seq(chunk(strlit "i")(strlit "n")32(wide_block memcpy_parts))
(chunk(strlit "i")(strlit "n")8(word_block memcpy_parts)))s
(fun u=>cursor u (strlit "i")(strlit "n") (8*blocks) (8*blocks) /\slot_copied_words origin u src dst (blocks)).
Proof.
intros C Start Apart Room;apply clean_sequence;eapply clean_mono.
- exact(chunk_footprint _ _ 32 (wide_block memcpy_parts) (8*blocks) (slot_copy_progress origin src dst) (fun st H=>H)
ltac:(lia) ltac:(lia) (fun x st Cap Cur Z=>slot_copy_step _ _ _ _ _ Cap Cur Z Apart Room) 0 s ltac:(lia) C Start).
- intros u [End Progress].
set(m:=chunk_end 0 (8*blocks)32) in *.
assert(EndRange:m<=8*blocks /\ m mod 8=0).
{ unfold m,chunk_end,chunk_count;rewrite N.sub_0_r,N.add_0_l;split;lia. }
eapply clean_mono.
+ exact(chunk_footprint _ _ 8 (word_block memcpy_parts) (8*blocks) (slot_copy_progress origin src dst) (fun st H=>H)
ltac:(lia) ltac:(lia) (fun x st Cap Cur Z=>slot_copy_last_step _ _ _ _ _ Cap Cur Z Apart Room) m u ltac:(lia) End Progress).
+ intros v [Final (_ & _ & j & Small & I & Z)].
assert(Eq:chunk_end m (8*blocks)8=8*blocks) by(unfold chunk_end,chunk_count;lia).
rewrite Eq in Final;split;[exact Final|].
assert(J:8*blocks=8*j) by(apply nonwrapping_cursor;[lia|lia|];pose proof(proj1 Final) as V;unfold has_word in V;rewrite I in V;unfold ValWord in V;congruence).
assert(j=blocks) by lia;subst j;exact Z.
Qed.
Theorem aligned_slot_copy {F} (s t:state 64 F) src dst v:
has_word s (strlit "src") src ->has_word s (strlit "dst") dst ->has_word s (strlit "n")(n2w (8*blocks)) ->
aligned 3 src ->aligned 3 dst ->disjoint_slot_words src dst ->w2n dst+(8*blocks)<dimword 64 ->
evaluate(function_body guestFn_memcpy,s)=(Some(panSem.Return v),t) ->slot_copied_words s t src dst (blocks).
Proof.
intros S D N As Ad Apart Room E;change(function_body guestFn_memcpy) with (scan_program(strlit "i")(strlit "n") memcpy_parts) in E.
destruct(returned_decl _ _ _ _ _ _ _ E) as (v0 & u & [= <-] & Body & ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s) in Body.
assert(C:cursor entry (strlit "i")(strlit "n") 0 (8*blocks)) by (unfold cursor,entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(Dst:has_word entry (strlit "dst") dst) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact D).
assert(Src:has_word entry (strlit "src") src) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
assert(Start:slot_copy_progress s src dst entry) by (split;[exact Src|split;[exact Dst|exists 0;split;[lia|split;[exact(proj1 C)|split;[reflexivity|intros j J;lia]]]]]).
pose proof(slot_copy_passes s entry src dst C Start Apart Room) as Pass.
destruct(after_clean (If (alignment_test memcpy_parts)(Seq(chunk(strlit "i")(strlit "n")32(wide_block memcpy_parts))(chunk(strlit "i")(strlit "n")8(word_block memcpy_parts))) panLang.Skip)
_ entry _ _ (fun u=>cursor u (strlit "i")(strlit "n") (8*blocks) (8*blocks) /\slot_copied_words s u src dst (blocks))
ltac:(unfold clean_post;rewrite take_true;[exact Pass|exact(aligned_copy_test entry src dst Src Dst As Ad)]) Body) as (mid & [Cur Data] & Tail).
unfold scan_suffix in Tail;do 2(rewrite (evaluate_eqn (Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate in Tail;
match type of Tail with context[evaluate(?lp,mid)]=>let Sk:=fresh in assert(Sk:evaluate(lp,mid)=(None,mid)) by
(apply skipped_loop;first[rewrite(chunk_guard_eval mid _ _ 8 true (8*blocks) (8*blocks) Cur ltac:(lia) ltac:(lia) ltac:(discriminate))|
rewrite(chunk_guard_eval mid _ _ 1 false (8*blocks) (8*blocks) Cur ltac:(lia) ltac:(lia) ltac:(reflexivity))];repeat match goal with |-context[?a<=??b]=>destruct(N.leb_spec a b);[lia|] | |-context[?a<??b]=>destruct(N.ltb_spec a b);[lia|] end;reflexivity);rewrite Sk in Tail end).
rewrite evaluate_eqn in Tail;cbn [result_expr memcpy_parts recover_scan guestFn_memcpy body evaluate_body eval] in Tail.
destruct (_<=?_) in Tail;[injection Tail as <- <-;exact Data|discriminate Tail].
Qed.
End SlotCopy.
End Qz57f.
