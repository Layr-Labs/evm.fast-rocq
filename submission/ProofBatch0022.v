From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0004 ProofBatch0003 ProofBatch0006 ProofBatch0007 ProofBatch0005 ProofBatch0001 ProofBatch0009 ProofBatch0014 ProofBatch0021 ProofBatch0013 ProofBatch0011 ProofBatch0010 ProofBatch0012 ProofBatch0008 ProofBatch0016 ProofBatch0015 ProofBatch0020.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz2c0.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2b7 Qz2b8.
Import Qz2ba Qz1bf.
Import Qz18.
Definition child_arena {F} (s:state 64 F) (e:word 64):=exists fp sp,
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp<=w2n e.
Lemma mapped_backward {F} p (s t:state 64 F) r : evaluate(p,s)=(r,t) -> mapped t -> mapped s.
Proof.
intros Run [C D];split;[rewrite <-(evaluate_code_invariant _ _ _ _ Run);exact C|
rewrite <-(proj1 (evaluate_invariants _ _ _ _ Run));exact D].
Qed.
Theorem cleared_frame_header_disjoint {F} (s t:state 64 F) e msg sm fm gas bank ret :
code s=guest_table -> has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
has_word s (strlit "stack_mark") sm -> has_word s (strlit "mem_mark") fm ->
aligned 3 e -> w2n e+280<=dimword 64 -> (w2n msg+176<=w2n e \/w2n e+280<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(frame_constructor_tail,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F),FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty") /\gas_cell u e 64=panSem.Word gas /\ gas_cell u e 72=panSem.Word bank /\
has_word u (strlit "msg") msg /\ has_word u (strlit "e") e /\
(forall a,(w2n a<w2n e \/w2n e+280<=w2n a) -> memory u a=memory s a) /\
memory t=memory last /\ globals t=globals last /\ (mapped s -> mapped u) /\ (child_arena s e -> child_arena u e) /\ evaluate(after_header,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Sm Fm Align Bounds Sep Room G B E.
destruct (call_then_return _ _ _ _ _ _ E) as (vs & pc & ls & sh & rv & z & A & L & Clear & Body).
cbn [extra.OPT_MMAP eval] in A;rewrite De in A;injection A as <-.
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
destruct (header_setup_store 208 (local_arg "stack_mark") _ _ _ e sm ret De0 Sm0 Stores) as (x & Lx & Gx & Ox & T1).
assert (Kx:has_word x (strlit "e") e /\ has_word x (strlit "stk") stack) by (unfold has_word;rewrite Lx;auto).
destruct Kx as [Ex Sx].
destruct (header_setup_store 8 (local_arg "stk") _ _ _ e stack ret Ex Sx T1) as (y & Ly & Gy & Oy & T2).
assert (Ey:has_word y (strlit "e") e) by (unfold has_word;rewrite Ly;exact Ex).
destruct (header_setup_store 232 (panLang.Const(n2w 32)) _ _ _ e (n2w 32) ret Ey eq_refl T2) as (w & Lw & Gw & Ow & Tail).
assert (Keys:has_word w (strlit "e") e /\ has_word w (strlit "msg") msg /\ has_word w (strlit "mem_mark") fm)
by (unfold has_word;rewrite Lw,Ly,Lx;auto).
destruct Keys as (Ew & Sw & Fw).
assert (Far:forall a,(w2n a<w2n e \/w2n e+280<=w2n a) -> memory w a=memory s a).
{ intros a Above;rewrite Ow,Oy,Ox;[|..];try solve [intro Eq;subst a;rewrite !frame_slot_offset in Above by lia;lia].
change (memory v a=memory s a);rewrite Mem;apply Clean;exact Above. }
assert (Cw:code w=guest_table).
{ pose proof (evaluate_code_invariant _ _ _ _ Tail) as Last.
pose proof (evaluate_code_invariant _ _ _ _ Stores) as Earlier.
rewrite Last in Earlier;exact (eq_trans Earlier (eq_trans Cv (eq_trans Cz C))). }
assert (Offset:forall i,i<=48 -> (w2n(msg+n2w i)%w<w2n e \/w2n e+280<=w2n(msg+n2w i)%w)) by (intros;rewrite frame_slot_offset by lia;lia).
assert (Mw:mapped s -> mapped w) by (intro Map;apply (mapped_backward _ _ _ _ Tail);exact (mapped_preserved _ _ _ _ E Map)).
destruct (frame_memory_to_gas_disjoint w endstate e msg fm gas bank ret Cw Ew Sw Fw Bounds Sep Room) as (u & last & Gas & Bank & Msg & Frame & Out & -> & (q & sp & Gu & Spw & Order) & MapU & End);
[unfold gas_cell;rewrite Far by (apply Offset;lia);exact G|unfold gas_cell;rewrite Far by (apply Offset;lia);exact B|exact Tail|].
assert (Map:mapped s -> mapped u) by auto.
assert (Arena:child_arena s e -> child_arena u e).
{ intros (oldfp & oldsp & Gfp & Gsp & Ordered & Below).
change (FLOOKUP (globals z) (strlit "scratch_ptr")=Some(ValWord hi)) in Hi.
change (FLOOKUP (globals z) (strlit "frame_mem_ptr")=Some(ValWord low)) in Low.
rewrite Gz,Gsp in Hi;injection Hi as <-;rewrite Gz,Gfp in Low;injection Low as <-.
specialize (Cap Ordered);change (w2n stack+1024<=w2n oldsp) in Cap.
assert (Gs:globals w=globals z |+ (strlit "scratch_ptr",ValWord stack)) by (rewrite Gw,Gy,Gx;exact Gl).
rewrite Gs,FLOOKUP_UPDATE in Spw;injection Spw as <-.
exists q,stack;rewrite Gu,!FLOOKUP_UPDATE,Gs,FLOOKUP_UPDATE;repeat split;try reflexivity;lia. }
assert(Key:FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty")).
{ rewrite Gu,FLOOKUP_UPDATE,Gw,Gy,Gx;change(globals entry) with (globals v);rewrite Gl,FLOOKUP_UPDATE;change(globals (set_locals _ (dec_clock _))) with (globals z);rewrite Gz;reflexivity. }
exists u,last;repeat first [assumption|reflexivity|split].
intros a Above;rewrite Out,Far by exact Above;reflexivity.
Qed.







Lemma mark_keeps_memory {F} (s t:state 64 F) name key pc ls sh ret :
FLOOKUP (code s) name=Some([],(panLang.Return(Var Global key),One)) ->
lookup_code (code s) name []=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls (dec_clock s))=(Some(panSem.Return ret),t) ->
memory t=memory s.
Proof.
intros Fn L E;unfold lookup_code in L;rewrite Fn in L.
destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;destruct (FLOOKUP _ _) in E;try discriminate E;destruct (_<=?_) in E;[injection E as _ <-;reflexivity|discriminate E].
Qed.
Theorem frame_new_header_disjoint {F} (s t:state 64 F) msg fp sp gas bank ret :
code s=guest_table -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP (globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists (u last:state 64 F) child,FLOOKUP(globals u)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty") /\ret=ValWord child /\ w2n fp<=w2n child /\ w2n child+280<=w2n sp /\
has_word u (strlit "e") child /\ has_word u (strlit "msg") msg /\
gas_cell u child 64=panSem.Word gas /\ gas_cell u child 72=panSem.Word bank /\
memory t=memory last /\ globals t=globals last /\ (mapped s -> mapped u) /\ child_arena u child /\ (forall a,(w2n a<w2n child \/w2n child+280<=w2n a) -> memory u a=memory s a) /\ evaluate(after_header,u)=(Some(panSem.Return ret),last).
Proof.
intros C Msg Fp Sp Order Sep Bound G B E.
assert (SM:FLOOKUP (code s) (strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One))) by (rewrite C;vm_compute;reflexivity).
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & m & u & last & Args & Look & M & Tail & ->).
injection Args as <-;pose proof (mark_keeps_memory s _ _ _ _ _ _ _ SM Look M) as Mu.
destruct (mark_binding_return _ _ _ _ _ _ _ _ _ SM Sp Look M) as (Gu & Cu & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail) as (vs & pc' & ls' & sh' & m & v & last' & Args & Look' & M' & Tail' & ->).
injection Args as <-.
lazymatch type of Look' with lookup_code (code ?st) _ _=_=>set (mid:=st) in Look' end.
assert (FM:FLOOKUP (code mid) (strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One))) by (change (code mid) with (code u);rewrite Cu,C;vm_compute;reflexivity).
pose proof (mark_keeps_memory mid _ _ _ _ _ _ _ FM Look' M') as Mv.
assert (FpM:FLOOKUP (globals mid) (strlit "frame_mem_ptr")=Some(ValWord fp)) by (change (globals mid) with (globals u);rewrite Gu;exact Fp).
destruct (mark_binding_return _ _ _ _ _ mid _ _ _ FM FpM Look' M') as (Gv & Cv & ->).
destruct (returned_bind_state _ _ _ _ _ _ _ _ Tail') as (vs & pc'' & ls'' & sh'' & ptr & z & last'' & Args & Look'' & Alloc & Rest & ->).
injection Args as <-;change (code v=code u) in Cv.
unfold lookup_code in Look'';change (code (set_var _ _ _)) with (code v) in Look'';rewrite Cv,Cu,C,scratch_lookup_sized in Look''.
destruct (_ && _)%bool in Look'';[injection Look'' as <- <- <-|discriminate Look''].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cz.
apply (scratch_sized_return (n2w 280) _ _ _) in Alloc;[|exact (eq_trans Cv (eq_trans Cu C))|reflexivity].
destruct Alloc as (p & low & S0 & F0 & Above & Room & -> & Mz & Gz).
change (globals v=globals u) in Gv.
cbn [set_var set_locals globals dec_clock set_clock] in S0,F0;rewrite Gv,Gu,Sp in S0;rewrite Gv,Gu,Fp in F0;injection S0 as <-;injection F0 as <-.
specialize (Room Order);set (e:=scratch_base (n2w 280) sp) in *;change (w2n e+280<=w2n sp) in Room.
lazymatch type of Rest with evaluate(_,?st)=_=>set (entry:=st) in Rest end.
assert (Keys:has_word entry (strlit "e") e /\ has_word entry (strlit "msg") msg /\ has_word entry (strlit "stack_mark") sp /\ has_word entry (strlit "mem_mark") fp)
by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Keys as (De & Sr & Stack & Mark).
assert (Al:aligned 3 e=true) by (unfold e,scratch_base;change (n2w 0-n2w 8:word 64)%w with ((UINT_MAXw:word 64)<<3)%w;rewrite <-align_bitwise_and;apply aligned_align).
change (memory z=memory v) in Mz;change (memory v=memory u) in Mv.
assert (Memory:memory entry=memory s) by (change (memory z=memory s);rewrite Mz,Mv,Mu;reflexivity).
assert (Ret:ret=ValWord e) by (eapply (returns_binding_sound _ _ frame_constructor_returns_allocation);[exact De|exact Rest]).
destruct (cleared_frame_header_disjoint entry last'' e msg sp fp gas bank ret (eq_trans Cz (eq_trans Cv (eq_trans Cu C))) De Sr Stack Mark Al ltac:(pose proof(w2n_lt sp);lia) ltac:(change(w2n fp<=w2n e) in Above;lia) Bound)
as (a & endstate & Key & Reg & Reserve & MsgA & Ea & Far & Mlast & Glast & Map & Arena & End);
[unfold gas_cell;rewrite Memory;exact G|unfold gas_cell;rewrite Memory;exact B|exact Rest|].
assert (A0:child_arena entry e).
{ exists fp,e;change (globals entry) with (globals z);rewrite Gz,!FLOOKUP_UPDATE;change (globals (set_locals _ (dec_clock _))) with (globals v);rewrite Gv,Gu;repeat split;try reflexivity;assumption || lia. }
specialize (Arena A0);assert (Ma:mapped s -> mapped a) by (intro Ms;apply Map;apply (mapped_backward _ _ _ _ Rest);exact (mapped_preserved _ _ _ _ E Ms)).
assert(Empty:FLOOKUP(globals a)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty")).
{ rewrite Key;change(globals entry) with (globals z);rewrite Gz,FLOOKUP_UPDATE;change(globals (set_locals _ (dec_clock _))) with (globals v);rewrite Gv,Gu;reflexivity. }
exists a,endstate,e;repeat first [assumption|reflexivity|split].
intros addr H;rewrite Far,Memory by exact H;reflexivity.
Qed.
End Qz2c0.

Module Qz2c1.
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
Import Qz3 Qz5 Qz1 Qz67 Qz4d Qz2b6 Qz2bd Qz2be Qz18 Qz74 Qz55 Qz56 Qz26 Qz89 Qz8c Qzde Qz51 Qzf5 Qz2b7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz4a Qz2bf Qz50 Qzd4.
Lemma scratch_after_store {F} (s t:state 64 F) p rhs fp e:
scratch_below s fp e ->evaluate(Store p rhs,s)=(None,t) ->scratch_below t fp e.
Proof. intros A E;unfold scratch_below;rewrite(proj2(store_keeps_bindings _ _ _ _ E));exact A. Qed.

Theorem frame_tail_message_pointer {F} (s t:state 64 F) fp e msg ret:
mapped s ->scratch_below s fp e ->has_word s (strlit "e") e ->has_word s (strlit "msg") msg ->
w2n e+280<=dimword 64 ->evaluate(after_bitmap,s)=(Some(panSem.Return ret),t) ->
gas_cell t e 112=panSem.Word msg.
Proof.
intros M Arena E Msg Room Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Stores & ->).
destruct(@child_list_safe F s u vs pc ls sh fp e e v M Arena ltac:(lia) V L B) as (Au & _).
lazymatch type of Stores with evaluate(_,?st)=_=>set (entry:=st) in Stores end.
assert(P:has_word entry (strlit "e") e /\has_word entry (strlit "msg") msg).
{ unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct(return_after_store _ _ _ _ _ _ Stores) as (a & Logs & More).
destruct(return_after_store _ _ _ _ _ _ More) as (b & Flag & More').
destruct(return_after_store _ _ _ _ _ _ More') as (c & Ptr & Tail).
pose proof(proj1(store_keeps_bindings _ _ _ _ Logs)) as L1;pose proof(proj1(store_keeps_bindings _ _ _ _ Flag)) as L2.
assert(Eb:has_word b (strlit "e") e) by (unfold has_word;rewrite L2,L1;exact(proj1 P)).
assert(Mb:has_word b (strlit "msg") msg) by (unfold has_word;rewrite L2,L1;exact(proj2 P)).
destruct(stored_word b c _ (Var Local(strlit "msg")) _ msg (increment_eval b _ _ (n2w 112) Eb) Mb Ptr) as (_ & Cell & _).
assert(Ac:scratch_below c fp e) by (exact(scratch_after_store _ _ _ _ _ _ (scratch_after_store _ _ _ _ _ _ (scratch_after_store _ _ _ _ _ _ (Au:scratch_below entry fp e) Logs) Flag) Ptr)).
assert(Mc:mapped c) by (exact(mapped_preserved _ _ _ _ Ptr (mapped_preserved _ _ _ _ Flag (mapped_preserved _ _ _ _ Logs (mapped_preserved _ _ _ _ B M:mapped entry))))).
assert(Ec:has_word c (strlit "e") e) by (unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Ptr));exact Eb).
destruct(@after_message_pointer_safe F c last fp e (e+n2w 112)%w ret Mc Ac Ec Room
ltac:(rewrite frame_slot_offset by lia;lia) Tail) as (_ & Keep).
change(memory last (e+n2w 112)%w=panSem.Word msg);rewrite Keep;exact Cell.
Qed.
End Qz2c1.

Module Qz2c2.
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
Import Qz3 Qz5 Qz1 Qz67 Qz4d Qz2b6 Qz2bd Qz2be Qz18 Qz74 Qz55 Qz56 Qz26 Qz89 Qz8c Qzde Qz51 Qzf5 Qz2b7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz4a Qz2bf Qz50 Qzd4.
Import Qz16d Qzef Qzd0.
Definition empty_word {F} (s:state 64 F):=exists w,FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord w).
Definition word_locals {F} keys (s:state 64 F):=forall k,List.In k keys ->exists w,has_word s k w.
Definition frame_effect {F} f args:=forall (s t:state 64 F) vs pc ls sh fp e a v,
mapped s ->scratch_below s fp e ->empty_word s ->w2n e<=w2n a ->
extra.OPT_MMAP(eval s) args=Some vs ->lookup_code(code s) f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
scratch_below t fp e /\empty_word t /\memory t a=memory s a /\exists w,v=ValWord w.
Lemma constructor_effect {F} (s t:state 64 F) fp sp e bytes a v:
w2n sp<=w2n e ->w2n e<=w2n a ->scratch_constructor_post s t fp sp bytes v ->
FLOOKUP(globals s)frame_key=Some(ValWord fp) ->empty_word s ->
scratch_below t fp e /\empty_word t /\memory t a=memory s a /\exists w,v=ValWord w.
Proof.
intros Below Above Post Fp (w & Empty);destruct(containers_below _ _ _ _ _ _ _ _ Below Above Post Fp) as (Ar & Mem).
destruct Post as (base & low & R & _ & _ & _ & G & _).
split;[exact Ar|split;[exists w;rewrite G,FLOOKUP_UPDATE;exact Empty|split;[exact Mem|exists base;exact R]]].
Qed.
Lemma list_effect {F} : @frame_effect F (strlit "lst_new_scratch") [panLang.Const(n2w 8);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M (sp & Fp & Sp & Order & Below) Empty Hi [= <-] L B.
assert (Fn:FLOOKUP guest_table (strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
exact (constructor_effect entry t fp sp e 24 a ret Below Hi
(scratch_list_region entry t fp sp (n2w 4) ret (proj1 M) eq_refl Fp Sp Order B) Fp Empty).
Qed.
Lemma table_effect {F} : @frame_effect F (strlit "htab_new_scratch") [panLang.Const(n2w 20);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M (sp & Fp & Sp & Order & Below) Empty Hi [= <-] L B.
assert (Fn:FLOOKUP guest_table (strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new_scratch,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set (entry:=st) in B end.
exact (constructor_effect entry t fp sp e 88 a ret Below Hi
(scratch_table_region entry t fp sp (n2w 20) (n2w 4) ret (proj1 M) eq_refl eq_refl Fp Sp Order B) Fp Empty).
Qed.

Lemma count_effect {F} args:@frame_effect F (strlit "htab_count") args.
Proof.
intros s t vs pc ls sh fp e a v M A Empty Hi Args Lookup Run.
assert(D:FLOOKUP guest_table(strlit "htab_count")=Some([(strlit "t",One)],(function_body guestFn_htab_count,One))) by (vm_compute;reflexivity).
pose proof(Lookup) as L;unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof(returned_expression _ _ _ _ Run) as R;destruct(read_one_scalar _ _ _ R) as ([w] & ->).
rewrite evaluate_eqn in Run;cbn [function_body guestFn_htab_count body evaluate_body] in Run;cbv [function_body guestFn_htab_count body] in R;rewrite R in Run.
destruct(_<=?_) in Run;[injection Run as <-|discriminate Run].
split;[exact A|split;[exact Empty|split;[reflexivity|exists w;reflexivity]]].
Qed.
Definition scalar_field keys (rhs:exp 64):Prop:=match rhs with
|panLang.Const _|panLang.Load One _=>True|Var Local k=>List.In k keys|Var Global k=>k=strlit "evm_empty"|_=>False end.
Lemma scalar_field_value {F} keys (s:state 64 F) rhs v:
word_locals keys s ->empty_word s ->scalar_field keys rhs ->eval s rhs=Some v ->exists w,v=ValWord w.
Proof.
intros Keys (zero & G) Good R;destruct rhs;cbn [scalar_field] in Good;try contradiction.
- injection R as <-;eauto.
- destruct v0;[destruct(Keys _ Good) as (w & V);change(FLOOKUP(locals s) m=Some v) in R;rewrite V in R|subst;change(FLOOKUP(globals s)(strlit "evm_empty")=Some v) in R;rewrite G in R];injection R as <-;eauto.
- destruct s0;try contradiction;destruct(read_one_scalar _ _ _ R) as ([w] & ->);exists w;reflexivity.
Qed.
Definition tail_preserves_message {F} keys (p:prog 64):=forall (s t:state 64 F) fp e a ret,
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->w2n e+280<=w2n a ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma field_tail {F} keys off rhs p: w2n off<280 ->scalar_field keys rhs ->@tail_preserves_message F keys p ->
@tail_preserves_message F keys (Seq(Store(Qz1.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(return_after_store _ _ _ _ _ _ Run) as (u & Store & Tail).
destruct(stored_value _ _ _ _ Store) as (v & V).
destruct(scalar_field_value _ _ _ _ K Empty Field V) as (w & ->).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ _ off Ptr) V Store) as (_ & _ & Other).
destruct(store_keeps_bindings _ _ _ _ Store) as (L & G).
rewrite(Next u t fp e a ret (mapped_preserved _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar) ltac:(unfold empty_word;rewrite G;exact Empty)
ltac:(unfold has_word;rewrite L;exact Ptr) ltac:(unfold word_locals,has_word;rewrite L;exact K) Sep Tail).
apply Other;intro Eq;subst a;unfold word_add in Sep;rewrite w2n_n2w in Sep;pose proof(N.Div0.mod_le (w2n e+w2n off) (dimword 64));lia.
Qed.

Lemma returned_field_tail {F} keys k f args p (s u last:state 64 F) vs pc ls sh fp e a ret v :
k<>strlit "e" ->@frame_effect F f args ->@tail_preserves_message F (k::keys) p ->
mapped s ->scratch_below s fp e ->empty_word s ->has_word s (strlit "e") e ->
word_locals keys s ->w2n e+280<=w2n a ->extra.OPT_MMAP(eval s) args=Some vs ->
lookup_code(code s) f vs=Some(pc,(ls,sh)) -> evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v (set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(lia) V L B) as (Au & Eu & Mem & w & ->).
set(st:=set_var k (ValWord w)(set_locals(locals s)u)) in *.
assert(Ke:has_word st (strlit "e") e) by (unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact Ptr).
assert(Kw:word_locals (k::keys) st).
{ intros key H;unfold st,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _) as [Eq|D];[exists w;reflexivity|destruct H as [Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret (mapped_preserved _ _ _ _ B M) Au Eu Ke Kw Sep Tail) Mem).
Qed.
Lemma bind_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@tail_preserves_message F (k::keys) p ->@tail_preserves_message F keys (DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as (vs & pc & ls & sh & v & u & last & V & L & B & Tail & ->).
exact(returned_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma assign_field_tail {F} keys k f args p:k<>strlit "e" ->@frame_effect F f args ->
@tail_preserves_message F (k::keys) p ->@tail_preserves_message F keys (Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64) in *.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s)) as [[r|] u] eqn:A;[injection Run as -> ->;exfalso;exact(frame_statement_exit c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn [evaluate_body] in A.
destruct(extra.OPT_MMAP _ _) as [vs|] eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _) as [[pc [ls sh]]|] eqn:L in A;[|discriminate A].
destruct(clock s=?0) in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s))) as [[r|] mid] eqn:B in A;try destruct r;try discriminate A.
destruct(negb _) in A;[discriminate A|];destruct(is_valid_value _ _ _ _) in A;[injection A as <-|discriminate A].
exact(returned_field_tail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Theorem frame_tail_outside {F}:@tail_preserves_message F [strlit "msg"] after_bitmap.
Proof.
apply(bind_field_tail _ (strlit "logs") _ _ _ ltac:(discriminate) (@list_effect F)).
do 3 (apply field_tail;[vm_compute;reflexivity|cbn;auto 10|]).
apply(bind_field_tail _ (strlit "del") _ _ _ ltac:(discriminate) (@table_effect F)).
do 3 (apply field_tail;[vm_compute;reflexivity|cbn;auto 10|]).
apply(bind_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
apply field_tail;[vm_compute;reflexivity|cbn;auto|].
apply(assign_field_tail _ (strlit "acc_n") _ _ _ ltac:(discriminate) (@count_effect F _)).
do 4 (apply field_tail;[vm_compute;reflexivity|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply return_local_state in Run;subst;reflexivity.
Qed.
End Qz2c2.

Module Qz2c3.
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
Import Qz3 Qz5 Qz1 Qzd4 Qz2bf Qz2bd Qz2b6 Qz18 Qz4a Qzde Qz2c0 Qz2b7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz2c1.
Theorem initialized_frame_fields {F} (s t:state 64 F) e msg fp sp len gas bank ret :
mapped s -> has_word s (strlit "e") e -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n e -> w2n e+280<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s e 64=panSem.Word gas -> gas_cell s e 72=panSem.Word bank ->
evaluate(after_header,s)=(Some(panSem.Return ret),t) ->
gas_cell t e 112=panSem.Word msg /\ ret=ValWord e /\ gas_cell t e 64=panSem.Word gas /\ gas_cell t e 72=panSem.Word bank /\ scratch_below t fp e.
Proof.
intros Map De Sr Fp Sp Ord Below Room Len Fit Reg Bank Run.
destruct (frame_gas_after_bitmap_mapped s t e msg fp sp len gas bank ret (proj1 Map) De Sr Fp Sp Ord Below Room Len Fit Reg Bank Run)
as (u & last & bm & G & B & Jd & Eu & Mu & Low & Size & Gu & MapU & Mt & Gt & Tail).
assert (Au:scratch_below u fp e).
{ exists bm;rewrite Gu,!FLOOKUP_UPDATE;repeat split;try reflexivity;try exact Fp;lia. }
assert (Ret:ret=ValWord e) by (eapply (returns_binding_sound (strlit "e") after_bitmap);[reflexivity|exact Eu|exact Tail]).
assert (Post:forall i,i<88 -> scratch_below last fp e /\ gas_cell t e i=gas_cell u e i).
{ intros i Off;unfold gas_cell;rewrite Mt;apply (frame_constructor_tail_safe u last fp e _ ret (MapU Map) Au Eu Room);[rewrite frame_slot_offset by lia;lia|exact Tail]. }
destruct (Post 64 ltac:(lia)) as (Bounds & Reg').
destruct (Post 72 ltac:(lia)) as (_ & Bank').
split;[unfold gas_cell;rewrite Mt;exact(frame_tail_message_pointer u last fp e msg ret (MapU Map) Au Eu Mu Room Tail)|].
rewrite Reg',Bank';repeat split;try assumption;unfold scratch_below in *;rewrite Gt;exact Bounds.
Qed.



Theorem frame_new_disjoint_fields {F} (s t:state 64 F) msg fp sp len gas bank ret :
mapped s -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child /\ w2n child+280<=w2n sp /\gas_cell t child 112=panSem.Word msg /\
gas_cell t child 64=panSem.Word gas /\ gas_cell t child 72=panSem.Word bank /\ child_arena t child.
Proof.
intros Map Msg Fp Sp Ord Sep Room Len Fit G B E.
destruct (frame_new_header_disjoint s t msg fp sp gas bank ret (proj1 Map) Msg Fp Sp Ord Sep Room G B E)
as (u & last & e & _ & R & LowFrame & Gap & Eu & Mu & Gas & Bank & Mt & Gt & MapU & (lo & hi & Low & High & Order & Below) & Far & Run).
assert (Lu:gas_cell u msg 120=panSem.Word len).
{ unfold gas_cell;rewrite Far by (rewrite frame_slot_offset by lia;lia);exact Len. }
destruct (initialized_frame_fields u last e msg lo hi len gas bank ret (MapU Map) Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia) Lu Fit Gas Bank Run) as (Pointer & Ret & Paid & Reserve & hi' & Lo & Hi & Bounds).
exists e;split;[exact R|split;[exact Gap|split;[unfold gas_cell;rewrite Mt;exact Pointer|]]].
split;[unfold gas_cell;rewrite Mt;exact Paid|split;[unfold gas_cell;rewrite Mt;exact Reserve|exists lo,hi';rewrite Gt;tauto]].
Qed.





Import Qz2c2.
Theorem frame_new_disjoint_payload {F} (s t:state 64 F) msg fp sp len gas bank ret:
mapped s ->empty_word s ->has_word s (strlit "msg") msg ->
FLOOKUP(globals s) frame_key=Some(ValWord fp) ->FLOOKUP(globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros Map Empty Msg Fp Sp Ord Sep Room Len Fit G B E.
destruct(frame_new_header_disjoint s t msg fp sp gas bank ret (proj1 Map) Msg Fp Sp Ord Sep Room G B E)
as (u & last & e & Key & R & LowFrame & Gap & Eu & Mu & Gas & Bank & Mt & Gt & MapU & (lo & hi & Low & High & Order & Below) & Far & Run).
assert(Lu:gas_cell u msg 120=panSem.Word len) by (unfold gas_cell;rewrite Far by (rewrite frame_slot_offset by lia;lia);exact Len).
destruct(frame_bitmap_footprint u last e msg lo hi len gas bank ret (proj1(MapU Map)) Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia) Lu Fit Gas Bank Run)
as (v & endstate & bm & Far' & _ & _ & _ & Ev & Mv & Base & Size & Globals & MapV & Mt' & _ & Tail).
assert(Ar:scratch_below v lo e) by (exists bm;rewrite Globals,!FLOOKUP_UPDATE;repeat split;try reflexivity;try exact Low;lia).
assert(EmptyV:empty_word v) by (unfold empty_word;rewrite Globals,FLOOKUP_UPDATE,Key;exact Empty).
assert(K:word_locals [strlit "msg"] v) by (intros k [<-|[]];exists msg;exact Mv).
intros a Above;rewrite Mt,Mt',(frame_tail_outside v endstate lo e a ret (MapV(MapU Map)) Ar EmptyV Ev K ltac:(lia) Tail),Far',Far by lia;reflexivity.
Qed.
Theorem frame_new_payload_memory {F} (s t:state 64 F) msg fp sp len gas bank ret:
mapped s ->empty_word s ->has_word s (strlit "msg") msg ->
FLOOKUP(globals s) frame_key=Some(ValWord fp) ->FLOOKUP(globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word gas ->gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Empty S Fp Sp O Sep Room L Fit G B E;exact(frame_new_disjoint_payload _ _ _ _ _ _ _ _ _ M Empty S Fp Sp O (or_intror Sep) Room L Fit G B E).
Qed.
End Qz2c3.

Module Qz2c4.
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
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import panLang.
Open Scope N_scope.

Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.

Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Local Opaque evaluate.
Import Qzd2.


Import Qzd3.

Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.
Local Opaque guest_table.

Import Qzde.

Import Qzf2 Qz2c3 Qz2c0 Qz18 Qz2b6 Qz1bf Qz2b7.
Theorem install_continuation_footprint {F} (s t:state 64 F) rec parent previous child kind msg ret :
has_word s (strlit "rec") rec -> has_word s (strlit "parent") parent ->
FLOOKUP (globals s) (strlit "cur_cont")=Some(ValWord previous) ->
has_word s (strlit "child") child -> has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(install_continuation,s)=(Some(panSem.Return ret),t) ->
ret=ValWord child /\ FLOOKUP (globals t) (strlit "ev")=Some(ValWord child) /\
FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ frame_link t rec parent previous kind msg /\
(forall a,(forall off,List.In off [0;8;16;40] -> a<>(rec+n2w off)%w) -> memory t a=memory s a).
Proof.
intros Rec P Prev Child K M E.
destruct (record_write_return 0 (Var Local(strlit "parent")) _ s t ret rec parent Rec P E)
as (u & L0 & G0 & W0 & O0 & E1).
assert (Ru:has_word u (strlit "rec") rec) by (unfold has_word;rewrite L0;exact Rec).
assert (PrevU:eval u (Var Global (strlit "cur_cont"))=Some(ValWord previous)) by
(change (FLOOKUP (globals u) (strlit "cur_cont")=Some(ValWord previous));rewrite G0;exact Prev).
destruct (record_write_return 8 _ _ u t ret rec previous Ru PrevU E1) as (v & L1 & G1 & W1 & O1 & E2).
assert (Rv:has_word v (strlit "rec") rec) by (unfold has_word;rewrite L1;exact Ru).
assert (Kv:eval v (Var Local(strlit "kind"))=Some(ValWord kind)) by
(unfold has_word in K;cbn [eval];rewrite L1,L0;exact K).
destruct (record_write_return 16 _ _ v t ret rec kind Rv Kv E2) as (z & L2 & G2 & W2 & O2 & E3).
assert (Rz:has_word z (strlit "rec") rec) by (unfold has_word;rewrite L2;exact Rv).
assert (Mz:eval z (Var Local(strlit "msg"))=Some(ValWord msg)) by
(cbn [eval];rewrite L2,L1,L0;exact M).
destruct (record_write_return 40 _ _ z t ret rec msg Rz Mz E3) as (a & L3 & G3 & W3 & O3 & E4).
assert (Ca:has_word a (strlit "child") child) by (unfold has_word;rewrite L3,L2,L1,L0;exact Child).
assert (Ra:has_word a (strlit "rec") rec) by (unfold has_word;rewrite L3;exact Rz).
apply (set_frame_global _ _ _ _ _ _ _ Ca) in E4;apply (set_frame_global _ _ _ (set_global (strlit "ev") (ValWord child) a) _ _ _ Ra) in E4.
rewrite evaluate_eqn in E4;cbn [evaluate_body eval set_global set_globals locals] in E4;rewrite Ca in E4.
destruct (_<=?_) in E4;[injection E4 as <- <-|discriminate E4].
split;[reflexivity|];cbn [empty_locals set_locals set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|]].
split;[|intros addr D;change (memory a addr=memory s addr);rewrite O3,O2,O1,O0 by (apply D;cbn;auto);reflexivity].
change (frame_link a rec parent previous kind msg);unfold frame_link,gas_cell in *.
rewrite <-(proj1 WORD_ADD_0 rec) at 1.
split;[rewrite O3,O2,O1 by frame_offsets;exact W0|].
split;[rewrite O3,O2 by frame_offsets;exact W1|split;[rewrite O3 by frame_offsets;exact W2|exact W3]].
Qed.

Import Qza1.
Theorem frame_open_tail_memory {F} (s t:state 64 F) child parent kind msg ret :
code s=guest_table -> child_arena s child -> continuation_word s ->
has_word s (strlit "parent") parent -> has_word s (strlit "child") child ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
evaluate(frame_open_tail,s)=(Some(panSem.Return ret),t) ->
(exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child) /\
(forall a,w2n child<=w2n a -> memory t a=memory s a).
Proof.
intros C (fp & sp & Fp & Sp & Order & Below) Prev P Ch K M E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & sh & rec & u & z & Args & L & Alloc & Tail & ->).
injection Args as <-.
unfold lookup_code in L;rewrite C,scratch_lookup_sized in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
pose proof (evaluate_code_invariant _ _ _ _ Alloc) as Cu.
apply (scratch_sized_return (n2w 104) _ _ _) in Alloc;[|exact C|reflexivity].
destruct Alloc as (p & lo & Hi & Low & _ & Room & -> & Mem & Gl).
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
split;[exists rec;split;[exact Cur|lia]|intros a Above].
change (memory z a=memory s a);rewrite Other.
- change (memory w a=memory s a);rewrite Clean by (right;lia);exact (f_equal (fun m=>m a) Mem).
- intros off Off Eq;subst a;assert (off<=40) by (cbn in Off;intuition lia).
rewrite frame_slot_offset in Above by (pose proof (w2n_lt sp);lia);lia.
Qed.

Import Qz2c2.
Theorem frame_open_disjoint_memory {F} (s t:state 64 F) parent kind msg fp sp len gas bank ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) -> w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,(empty_word s ->forall a,w2n sp<=w2n a ->memory t a=memory s a) /\ ret=ValWord child /\ FLOOKUP (globals t) (strlit "ev")=Some(ValWord child) /\
w2n child+280<=w2n sp /\gas_cell t child 112=panSem.Word msg /\ gas_cell t child 64=panSem.Word gas /\ gas_cell t child 72=panSem.Word bank /\
(exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child).
Proof.
intros Map Ev Cont K Msg Fp Sp Order Sep Room Len Fit Gas Bank E.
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
destruct (frame_new_disjoint_fields entry u msg fp sp len gas bank val Map eq_refl Fp Sp Order Sep Room Len Fit Gas Bank New) as (child & -> & Gap & Ptr & Reg & Reserve & Arena).
lazymatch type of Tail with evaluate(_,?st)=_=>set (v:=st) in Tail end.
assert (Ch:has_word v (strlit "child") child) by (unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof (returns_binding_sound _ _ checked_open_return v z child ret Ch Tail) as Result.
rewrite Result in Ret;injection Ret as <-.
assert (Cv:code v=guest_table) by exact (eq_trans (evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert (Post:(exists ptr,FLOOKUP (globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a -> memory z a=memory u a)).
{ apply (frame_open_tail_memory v z child parent kind msg ret Cv Arena (continuation_word_preserved _ _ _ _ (Cont:continuation_word entry) New));try exact Ch;try exact Tail;
unfold v,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption || reflexivity. }
destruct Post as (Position & Keep).
assert(Far:empty_word s ->forall a,w2n sp<=w2n a ->memory z a=memory s a).
{ intros Empty a Above;rewrite Keep by lia;exact(frame_new_disjoint_payload entry u msg fp sp len gas bank (ValWord child) Map Empty eq_refl Fp Sp Order Sep Room Len Fit Gas Bank New a Above). }
exists child;split;[exact Far|];split;[exact Result|split;[exact Global|split;[exact Gap|]]].
split;[change(memory z (child+n2w 112)%w=panSem.Word msg);rewrite Keep;[exact Ptr|rewrite frame_slot_offset by (pose proof(w2n_lt sp);lia);lia]|].
split;[|split;[|exact Position]];[change (memory z (child+n2w 64)%w=panSem.Word gas)|change (memory z (child+n2w 72)%w=panSem.Word bank)];rewrite !Keep;try (rewrite frame_slot_offset by (pose proof (w2n_lt sp);lia);lia);auto.
Qed.
Theorem frame_open_message_memory {F} (s t:state 64 F) parent kind msg fp sp len gas bank ret :
mapped s -> FLOOKUP (globals s) (strlit "ev")=Some(ValWord parent) -> continuation_word s ->
has_word s (strlit "kind") kind -> has_word s (strlit "msg") msg ->
FLOOKUP (globals s) frame_key=Some(ValWord fp) -> FLOOKUP (globals s) scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp -> w2n sp<=w2n msg -> w2n msg+176<=dimword 64 ->
gas_cell s msg 120=panSem.Word len -> w2n len+63<dimword 64 ->
gas_cell s msg 40=panSem.Word gas -> gas_cell s msg 48=panSem.Word bank ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,(empty_word s ->forall a,w2n sp<=w2n a ->memory t a=memory s a) /\ ret=ValWord child /\ FLOOKUP (globals t) (strlit "ev")=Some(ValWord child) /\
w2n child+280<=w2n sp /\gas_cell t child 112=panSem.Word msg /\ gas_cell t child 64=panSem.Word gas /\ gas_cell t child 72=panSem.Word bank /\
(exists rec,FLOOKUP (globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child).
Proof. intros M Ev Cont K Msg Fp Sp Order Sep Room Len Fit Gas Bank Run.
exact(frame_open_disjoint_memory _ _ _ _ _ _ _ _ _ _ _ M Ev Cont K Msg Fp Sp Order (or_intror Sep) Room Len Fit Gas Bank Run).
Qed.
End Qz2c4.

Module Qz2c5.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz55 Qz2c4 Qz18 Qz2b6.
Definition resume_fields:list (N*mlstring):=[
(24,strlit "snapshot");(96,strlit "csnap");(48,strlit "child_mark");(56,strlit "child_mem_mark");
(64,strlit "new_account_charged");(72,strlit "out_start");(80,strlit "out_size");(88,strlit "contract_address")].
Definition start_frame_call:prog 64:=Seq (Call (Some(None,None)) (strlit "frame_start") [])
(panLang.Return (panLang.Const(n2w 0))).
Fixpoint fill_resume (fields:list (N*mlstring)) :prog 64:=match fields with
| []=>start_frame_call
| (off,key)::rest=>Seq (Store (gas_addr (strlit "cur_cont") off) (Var Local key)) (fill_resume rest)
end.












Definition resume_setup:=DecCall (strlit "snapshot") One (strlit "state_snapshot") [] (fill_resume resume_fields).
Definition after_open:prog 64:=Seq panLang.Skip (Seq panLang.Skip resume_setup).
Definition resume_args:=List.map strlit ["child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"].
Definition scalar_locals {F} (s:state 64 F) keys:=forall k,List.In k keys -> exists w,has_word s k w.




Import Qz2c2.
End Qz2c5.

Module Qz2c6.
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
Import Qz3 Qz5 Qz1 Qz4d Qz8c Qz67 Qzdd Qz8f Qzef Qzd0 Qza1 Qzed Qzf0 Qzd4 Qz2c.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzf1.
Import Qz4c Qz42 Qzf2.
Import Qzf3 Qz51 Qz50 Qzd1 Qzf4 Qz5c Qzf5 Qzde Qz68.
Import Qzf6 Qzdb Qz122.
Import MessageFields Qz4e Qz4a Qz40.
Import alignment.
Import Qz1cf Qz1d0.
Import Qz2c4 Qz2b6.

Import Qz2c5 Qz55 Qz2c2 Qz18.
Fixpoint saved_key (fields:list(N*mlstring)) (slot:N):option mlstring:=
match fields with []=>None | (offset,key)::rest=>
match saved_key rest slot with Some k=>Some k|None=>if offset=?slot then Some key else None end end.

Definition stored_fields {F} (fields:list(N*mlstring)) (s entry:state 64 F) rec:=
forall slot,slot<104 -> match saved_key fields slot with
| Some key=>forall w,has_word s key w ->gas_cell entry rec slot=panSem.Word w
| None=>gas_cell entry rec slot=gas_cell s rec slot end.











Import Qz2b5.
End Qz2c6.

Module Qz2c7.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem.
Import Ast.
Import Qz17b Qz17a Qz81 Qz5 Qz3 Qzd4 Qzf2 Qz2c6 Qz55.
Open Scope N_scope.

Definition refund_value (flag:word 64):N:=if bool_decide(flag=n2w 0) then 0 else 183600.

Inductive pending_refunds {F} (s:state 64 F) (root:word 64):word 64->list (word 64*word 64)->Prop:=
| refunds_root :gas_cell s root 16=panSem.Word(n2w 0) ->pending_refunds s root root []
| refunds_child rec prev kind flag tail:
kind<>n2w 0 ->gas_cell s rec 16=panSem.Word kind ->gas_cell s rec 8=panSem.Word prev ->
gas_cell s rec 64=panSem.Word flag ->pending_refunds s root prev tail ->
pending_refunds s root rec ((rec,flag)::tail).

Definition refundable_total (stack:list (word 64*word 64)):=fold_right (fun p n=>refund_value(snd p)+n) 0 stack.
End Qz2c7.

Module Qz2c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz8c Qz5 Qz3 Qz81 Qze1 ProtectedGlobal Qz17a Qz9e Qz2b4 Qz2b5 Qz17b.
Open Scope N_scope.

Local Opaque evaluate guest_table.
Definition frame_offset (e:exp 64):option (word 64):=match e with
| Op Add [Var Global k;Const n]=>if bool_decide(k=strlit "ev") then Some n else None
| _=>None end.
Definition scalar_store (e:exp 64):bool:=match e with Const _|Op _ _=>true|_=>false end.
Definition slot_write offsets a e:=
match frame_offset a with Some w=>existsb (fun i=>bool_decide(w=n2w i)) offsets && scalar_store e|None=>false end.
Fixpoint frame_writes (allow:mlstring->bool) (offsets:list N) (p:prog 64):bool:=match p with
| Store a e=>slot_write offsets a e
| Seq a b|If _ a b=>frame_writes allow offsets a && frame_writes allow offsets b
| Dec _ _ _ b=>frame_writes allow offsets b
| Call(Some(None,None)) f _=>allow f
| Assign Global k _=>bool_decide(k<>strlit "ev")
| Assign Local _ _|panLang.Skip|panLang.Return _|Raise _ _=>true
| _=>false end.
Lemma writes_keep_pointer allow offsets p:frame_writes allow offsets p=true ->
globals_check (strlit "ev") allow p=true.
Proof.
induction p;cbn [frame_writes globals_check];intro Q;try discriminate Q;try reflexivity;try exact Q;try (apply IHp,Q).
- rewrite Bool.andb_true_iff in *;destruct Q as [A B];auto.
- rewrite Bool.andb_true_iff in *;destruct Q as [A B];auto.
Qed.

Lemma checked_slot_word {F} offsets a e (s:state 64 F) ev dst v:
slot_write offsets a e=true ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s a=Some(ValWord dst) ->eval s e=Some v ->
exists i w,List.In i offsets /\dst=(ev+n2w i)%w /\v=ValWord w.
Proof.
unfold slot_write;destruct(frame_offset a) as [off|] eqn:Addr;[|discriminate].
intros Q G A V;apply Bool.andb_true_iff in Q as [Offset Sc];apply existsb_exists in Offset as (i & In & Same).
apply bool_decide_spec in Same;subst off;exists i.
assert(Shape:a=gas_addr (strlit "ev") i).
{ unfold frame_offset in Addr.
repeat first [discriminate Addr|match type of Addr with context [if bool_decide ?P then _ else _] =>
destruct(bool_decide P) eqn:K in Addr;[apply bool_decide_spec in K;subst|discriminate Addr] end|
match type of Addr with context [match ?x with _=>_ end]=>destruct x end].
injection Addr as ->;reflexivity. }
rewrite Shape,(gas_address_eval _ _ _ _ G) in A;injection A as <-.
destruct e;cbn [scalar_store] in Sc;try discriminate Sc.
- cbn [eval] in V;injection V as <-;eauto.
- destruct(op_returns_word _ _ _ _ V) as (w & ->);eauto.
Qed.

Definition slot_calls allow offsets:=forall f (vs:list(panSem.v 64)) b ls rt,
allow f=true ->lookup_code guest_table f vs=Some(b,(ls,rt)) ->frame_writes allow offsets b=true.
Lemma reached_frame_slots {F} root (start:state 64 F) ev allow offsets:
code start=guest_table ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env (strlit "ev") F allow ->slot_calls allow offsets ->frame_writes allow offsets root=true ->
forall p s,reached root start p s ->
frame_writes allow offsets p=true /\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev).
Proof.
intros Code Active G Calls Check p s Path;induction Path;[auto|destruct IHPath as [P Ev]].
pose proof(path_code _ _ Code _ _ Path) as C.
destruct H;cbn [frame_writes] in P;try discriminate P.
- auto.
- apply Bool.andb_true_iff in P;tauto.
- apply Bool.andb_true_iff in P as [A B];split;[exact B|].
rewrite(globals_check_sound _ _ G _ (writes_keep_pointer _ _ _ A) _ _ _ C H);exact Ev.
- apply Bool.andb_true_iff in P;destruct(negb _);tauto.
- destruct kind as [[[dst|] [h|]]|];try discriminate P.
destruct H as (vs & _ & L & _);rewrite C in L;split;[exact(Calls _ _ _ _ _ P L)|exact Ev].
- destruct dst;discriminate P.
Qed.

Theorem frame_slots_separate {F} root (start:state 64 F) ev allow offsets addr:
code start=guest_table ->FLOOKUP(globals start)(strlit "ev")=Some(ValWord ev) ->
@global_env (strlit "ev") F allow ->slot_calls allow offsets ->frame_writes allow offsets root=true ->
(forall i,List.In i offsets ->addr<>(ev+n2w i)%w) ->table_writes_separate root start addr.
Proof.
intros C Ev G Calls Check Disjoint;split.
- intros a e s dst v R A V;destruct(reached_frame_slots _ _ _ _ _ C Ev G Calls Check _ _ R) as [Ok Es].
destruct(checked_slot_word _ _ _ _ _ _ _ Ok Es A V) as (i & w & H & -> & ->).
split;[exact(Disjoint _ H)|exact I].
- intros a e s dst R;discriminate(proj1(reached_frame_slots _ _ _ _ _ C Ev G Calls Check _ _ R)).
Qed.

Definition release_names:=List.map strlit ["scratch_release";"frame_mem_release";"pc_add"].
Definition member_name (names:list mlstring) (key:mlstring):=existsb (fun x=>bool_decide(x=key)) names.
Definition slot_routine allow offsets key:=match FLOOKUP guest_table key with
|Some(_,(body,_))=>frame_writes allow offsets body |None=>false end.
Example release_checked:
forallb (slot_routine (member_name release_names) [0]) release_names=true /\
forallb (preserves_key (strlit "ev") 4) release_names=true /\
frame_writes (member_name release_names) [0] cleanup_release=true.
Proof. vm_compute;auto. Qed.
Lemma member_name_in names f:member_name names f=true ->List.In f names.
Proof. intro Q;apply existsb_exists in Q as (x & H & Eq);apply bool_decide_spec in Eq;subst;exact H. Qed.
Lemma slot_calls_checked names offsets:
forallb (slot_routine (member_name names) offsets) names=true ->
slot_calls (member_name names) offsets.
Proof.
intros Q f vs b ls rt H L;apply member_name_in in H;apply forallb_forall with (x:=f) in Q;[|exact H].
unfold slot_routine in Q;destruct(FLOOKUP guest_table f) as [[args [p sh]]|] eqn:D;[|discriminate Q].
unfold lookup_code in L;rewrite D in L;destruct(_ && _)%bool in L;[injection L as <- _ _;exact Q|discriminate L].
Qed.
Lemma slot_globals_checked {F} names depth:
forallb (preserves_key (strlit "ev") depth) names=true ->@global_env(strlit "ev") F (member_name names).
Proof.
intros Q f H;apply member_name_in in H;apply forallb_forall with (x:=f) in Q;[|exact H].
exact(preserves_key_sound _ _ _ Q).
Qed.



Import Qzec Qz2c Qz1 Qz2c7 Qzd4 Qzc Qz10.
Definition jump_slots:list N:=[0;64;184].
Definition jump_helpers:=List.map strlit ["charge_gas";"pc_add"].
Example jump_slot_certificate:
forallb (slot_routine (member_name jump_helpers) jump_slots) jump_helpers=true /\
forallb (preserves_key (strlit "ev") 4) jump_helpers=true /\
frame_writes (member_name jump_helpers) jump_slots (function_body guestFn_op_jumpdest)=true /\
forallb (preserves_key (strlit "cur_cont") 4) jump_helpers=true /\
globals_check (strlit "cur_cont") (member_name jump_helpers) (function_body guestFn_op_jumpdest)=true.
Proof. vm_compute;auto. Qed.

Theorem jump_dispatch_footprint {F} (s t:state 64 F) ev before rv k:
code s=guest_table ->has_word s (strlit "op") (n2w 91) ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
eval s (gas_load(strlit "ev")64)=Some(ValWord before) ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->source_work statement_steps dispatcher s=Some k ->
exists after,gas_cell t ev 64=panSem.Word after /\w2n after+1=w2n before /\k<=217 /\
FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont") /\
(forall addr,(forall i,List.In i jump_slots ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
Proof.
intros C Op Ev Balance Run Work.
destruct(dispatched_jumpdest_debit _ _ _ _ _ _ C Op Ev Balance Run Work) as (after & New & Used & Cap).
destruct(dispatch_route_sound _ _ _ jumpdest_route s Op) as (_ & Path & _).
rewrite Path in Run;destruct(nullary_leaf_returns _ _ _ _ _ C jumpdest_lookup Run) as (out & z & Body & Mem & Gl).
set(en:=set_locals FEMPTY (dec_clock s)) in Body.
destruct jump_slot_certificate as (Calls & G & Check & Keys & Cont).
pose proof(@slot_globals_checked F _ _ G) as Env.
assert(Gc:@global_env (strlit "cur_cont") F (member_name jump_helpers)).
{ intros f H;apply member_name_in in H;apply forallb_forall with (x:=f) in Keys;[|exact H].
exact(preserves_key_sound _ _ _ Keys). }
exists after;split;[exact New|split;[exact Used|split;[lia|]]];rewrite Gl;split.
- rewrite(globals_check_sound _ _ Env _ (writes_keep_pointer _ _ _ Check) en z _ C Body);exact Ev.
- split;[exact(globals_check_sound _ _ Gc _ Cont en z _ C Body)|intros addr Sep;rewrite Mem].
assert(L:=frame_slots_separate (function_body guestFn_op_jumpdest) en ev _ _ addr C Ev Env (slot_calls_checked _ _ Calls) Check Sep).
exact(run_memory_cell (function_body guestFn_op_jumpdest) en addr C L (_,_) (reached_root _ _) eq_refl _ _ Body).
Qed.
End Qz2c8.

Module Qz2c9.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz2b5 Qzf2 Qz2c4 Qzd4 Qz4a Qz3 Qz1 Qz4e Qz63 Qz2b6 Qz2c2 Qzde Qz18.
Open Scope N_scope.

Inductive saved_gas {F} (s:state 64 F) (lower:N):word 64->N->Prop:=
| saved_root rec:lower<=w2n rec ->w2n rec+104<=dimword 64 ->
gas_cell s rec 16=panSem.Word(n2w 0) ->saved_gas s lower rec 0
| saved_parent rec parent prev kind msg pr pb ancestors:
lower<=w2n rec ->w2n rec+104<=dimword 64 ->lower<=w2n parent ->w2n parent+280<=dimword 64 ->
kind<>n2w 0 ->frame_link s rec parent prev kind msg ->
gas_cell s parent 64=panSem.Word pr ->gas_cell s parent 72=panSem.Word pb ->
saved_gas s lower prev ancestors ->saved_gas s lower rec (w2n pr+w2n pb+ancestors).
Definition live_gas {F} (s:state 64 F) total:=exists ev rec reg bank ancestors,
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
gas_cell s ev 64=panSem.Word reg /\gas_cell s ev 72=panSem.Word bank /\
saved_gas s 0 rec ancestors /\total=w2n reg+w2n bank+ancestors.
End Qz2c9.

Module Qz2ca.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz2c8 Qz2c7 Qz2c9 Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz54 Qz1 Qzd4 Qz149 Qz68.
Open Scope N_scope.

Import extra.
Import panLang.
Import panProps.
Import Qz64 Qz11 Qz4a Qz50 Qz1af Qz1b9 Qzc Qz10 Qzec Qz8c Qz2c Qz1b4 Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition halted_active {F} (s:state 64 F):=eval s (gas_load(strlit "ev")104)=Some(ValWord(n2w 0)).



Lemma halted_frame_selection {F} (s t:state 64 F) k:
halted_active s ->evaluate(frame_step_select,s)=(None,t) ->source_work statement_steps frame_step_select s=Some k ->
t=set_var(strlit "done")(ValWord(n2w 1))s /\ (k=9 \/ k=16).
Proof.
intros Halt E W;destruct(choose_frame_step _ _ _ _ _ E W) as [(-> & ->)|(j & Next & J & ->)].
- split;[reflexivity|left;reflexivity].
- rewrite evaluate_eqn in Next;cbn [evaluate_body] in Next.
rewrite source_work_unfold in J;cbn [work_layer] in J.
lazymatch type of Next with context[eval s ?g]=>assert(Off:eval s g=Some(ValWord(n2w 1))) by
(change(eval s (Cmp asm.Equal (gas_load(strlit "ev")104)(Const(n2w 0)))=Some(ValWord(n2w 1)));
unfold halted_active in Halt;cbn [eval] in *;rewrite Halt;reflexivity);rewrite Off in Next,J end.
change (negb(bool_decide((n2w 1:word 64)=n2w 0))) with true in Next,J.
destruct(assignment_state _ _ _ _ Next) as (v & [= <-] & ->).
split;[reflexivity|right;injection J as <-;reflexivity].
Qed.

Lemma halted_iteration_cleanup {F} (s t:state 64 F) k:
halted_active s ->evaluate(frame_iteration,s)=(None,t) -> source_work statement_steps frame_iteration s=Some k ->
cleanup_step s t k.
Proof.
intros Stop E W;destruct(scoped_step_work _ _ _ _ _ _ _ E W) as (v & u & n & [= <-] & Body & N & -> & K).
destruct(normal_sequence_work _ _ _ _ _ Body N) as (mid & j & h & Sel & J & Fin & H & ->).
destruct(halted_frame_selection (before_selection s) mid j Stop Sel J) as (-> & Cases).
exists (set_var(strlit "done")(ValWord(n2w 1))(before_selection s)),u,h.
split;[exact Sel|split;[apply Qz150.bind_same|split;[reflexivity|split;[exact Fin|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h)) in K;lia.
Qed.
Definition needs_cleanup {F} (s:state 64 F):=halted_active s \/frame_stopped s.



Fixpoint stop_work es:=match es with
| []=>0 | e::tl=>(match e with opcode_returned b _=>if bool_decide(b=n2w 0) then event_work e else 0 | _=>0 end)+stop_work tl end.
End Qz2ca.

Module Qz2cb.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import string.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz2c8 Qz2c7 Qz2c9 Qz1bd Qz1b3 Qz1b0 Qz1a9 Qz54 Qz1 Qzd4 Qz149 Qz68.
Open Scope N_scope.

Import extra.
Import panLang.
Import panProps.
Import Qz64 Qz11 Qz4a Qz50 Qz1af Qz1b9 Qzc Qz10 Qzec Qz8c Qz2c Qz1b4 Qzf.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz18d Qz2ca Qz40 Qz1b2 Qz73.
Lemma call_keeps_go {F} (s t:state 64 F) k:
code s=guest_table ->evaluate(frame_dispatch_call,s)=(None,t) ->source_work statement_steps frame_dispatch_call s=Some k ->
FLOOKUP(locals t)(strlit "go")=FLOOKUP(locals s)(strlit "go").
Proof.
intros C E W;destruct(frame_fetch_byte s t E) as (b & B).
destruct(frame_call_execution _ _ _ _ C B E W) as (z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- reflexivity.
- destruct (discard_returned_grade _ _ _ _ _ Handler H) as (vs & p & ls & sh & rv & fin & n & _ & _ & _ & _ & -> & _).
cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma leave_other_local {F} (s t:state 64 F) key name:key<>name ->
FLOOKUP(locals(leave_local s t key))name=FLOOKUP(locals t)name.
Proof.
intro D;unfold leave_local;cbn [set_locals locals];unfold res_var.
destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
Qed.

Lemma guard_or_cleanup {F} (s t:state 64 F) k:
code s=guest_table ->evaluate(frame_iteration,s)=(None,t) ->source_work statement_steps frame_iteration s=Some k ->
cleanup_step s t k \/eval t frame_guard=eval s frame_guard.
Proof.
intros C E W.
destruct (scoped_step_work _ _ _ _ _ _ _ E W) as (v & fin & b & [= <-] & Body & B & -> & K).
destruct (normal_sequence_work _ _ _ _ _ Body B) as (mid & j & h & Select & J & Finish & H & ->).
destruct (frame_step_selection _ _ _ Select J) as [(D & Data & Choices)|(pc & u & n & Pc & Call & N & -> & ->)].
- left;exists mid,fin,h;split;[exact Select|split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h)) in K;lia.
- right;assert (D:has_word u (strlit "done")(n2w 0)).
{ unfold has_word;rewrite (frame_call_preserves_done (frame_call_state (before_selection s) pc) u n C Call N).
unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Finish with evaluate(_,?st)=_=>set (last:=st) in * end.
assert (Dl:has_word last (strlit "done")(n2w 0)).
{ unfold last;apply leave_word;[discriminate|apply leave_word;[discriminate|exact D]]. }
destruct(finish_skipped last fin h Dl Finish H) as (-> & _).
unfold frame_guard;cbn [eval];rewrite leave_other_local by discriminate;unfold last;rewrite !leave_other_local by discriminate.
rewrite(call_keeps_go (frame_call_state(before_selection s)pc) u n C Call N);unfold frame_call_state,before_selection;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2cb.

Module Qz2cc.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb.
Open Scope N_scope.
Definition unbound_key (keys:list mlstring) name:=negb(existsb (fun x=>bool_decide(x=name)) keys).
Fixpoint check_local_post (marks:prog 64->bool) keys (p:prog 64):bool:=
if marks p then true else match p with
|Seq a b|If _ a b=>check_local_post marks keys a && check_local_post marks keys b
|Dec k _ _ b|DecCall k _ _ _ b=>unbound_key keys k && check_local_post marks keys b
|_=>forallb(fun k=>framed k p)keys end.
Section LocalPost.
Context {F:Type} (root:prog 64) (start:state 64 F) (keys:list mlstring)
(P:state 64 F->Prop) (keep:forall s t,same_slots keys s t->P s->P t)
(marks:prog 64->bool)
(marked:forall p s t,marks p=true->reached root start p s->evaluate(p,s)=(None,t)->P s->P t).
Lemma restore_post k (s t:state 64 F):unbound_key keys k=true -> P t -> P(leave_local s t k).
Proof.
intros K;apply keep;intros key In;apply leave_other_local;intro Eq;subst key.
unfold unbound_key in K;apply Bool.negb_true_iff in K.
assert(existsb (fun x=>bool_decide(x=k))keys=true) by(apply existsb_exists;exists k;split;[exact In|apply bool_decide_spec;reflexivity]);congruence.
Qed.
Local Opaque evaluate.
Theorem check_local_post_sound p:check_local_post marks keys p=true ->
forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->P s ->P t.
Proof.
induction p;intro C;cbn [check_local_post] in C;
match type of C with context[if ?test then true else _]=>destruct test eqn:Mark end;
try solve[intros;eapply marked;eassumption].
all:try solve[intros st t R E;apply keep;intros k In;apply forallb_forall with (x:=k) in C;[exact(framed_sound k _ C st t None E I)|exact In]].
all:apply Bool.andb_true_iff in C as [A B];intros st t R E Old.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval st e) as [v|] eqn:Val;[|discriminate].
destruct(bool_decide _) eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(p,_)) as [r z] eqn:T;injection E as -> <-.
apply(restore_post m st z A);eapply(IHp B);[eapply reached_child;[exact R|eapply dec_run;[exact Val|exact Sh]]|exact T|].
apply(keep st);[exact(unshadowed keys m st st v (proj1(Bool.negb_true_iff _) A))|exact Old].
- destruct(sequence_normal _ _ _ _ E) as (u & L & T);eapply(IHp2 B);[eapply reached_child;[exact R|eapply seq_right_run;exact L]|exact T|].
apply(IHp1 A st u);[eapply reached_child;[exact R|constructor]|exact L|exact Old].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval st e) as [[[w]| | ]|] eqn:Val;try discriminate.
pose proof(reached_child _ _ _ _ _ _ R (branch_run e p1 p2 st w Val)) as Here.
destruct(negb _) eqn:Which;[exact(IHp1 A st t Here E Old)|exact(IHp2 B st t Here E Old)].
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|discriminate].
destruct(lookup_code _ _ _) as [[pc [ls rt]]|] eqn:L;[|discriminate];destruct(clock st=?0) eqn:Clock;[discriminate|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(pc,set_locals ls(dec_clock st))) as [[exit|] u] eqn:Call;[destruct exit|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[apply Bool.andb_true_iff in Sh as [S T];apply bool_decide_spec in S,T|discriminate].
destruct(evaluate(p,_)) as [r z] eqn:Run;injection E as -> <-.
apply(restore_post m st z A);eapply(IHp B);[eapply reached_child;[exact R|exact(continuation_run m s m0 l p st pc ls rt v u (ex_intro _ vs (conj Args(conj L Clock))) Call S T)]|exact Run|].
eapply(keep st);[eapply unshadowed;exact(proj1(Bool.negb_true_iff _) A)|exact Old].
Qed.
End LocalPost.
End Qz2cc.

Module Qz2cd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Definition advance_by (delta:exp 64):prog 64:=
Seq (Assign Local(strlit "next_level")(Op Add [Var Local(strlit "level");delta]))
(Assign Local(strlit "go")(panLang.Const(n2w 1))).


Definition advance_arg (p:prog 64):option (exp 64):=match p with
|Seq (Assign Local k (Op Add [Var Local l;d])) (Assign Local g (panLang.Const w))=>
if bool_decide(k=strlit "next_level" /\l=strlit "level" /\g=strlit "go" /\w=n2w 1) then Some d else None
|_=>None end.




Definition pending_level {F} (s:state 64 F):=inactive (strlit "go") s \/ local_index s "level"<local_index s "next_level".
Definition insert_keys:=map strlit ["go";"level";"next_level"].
Lemma keep_pending {F} (s t:state 64 F):same_slots insert_keys s t ->pending_level s ->pending_level t.
Proof.
intros Keep;unfold pending_level,inactive,local_index,ordered_index,has_word;
rewrite (Keep (strlit "go") ltac:(left;reflexivity)),(Keep (strlit "level") ltac:(right;left;reflexivity)),
(Keep (strlit "next_level") ltac:(right;right;left;reflexivity));tauto.
Qed.
Local Opaque evaluate.


Definition insert_choice:=match insert_row with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Seq p _)))))=>p
|_=>panLang.Skip end.
End Qz2cd.

Module Qz2ce.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Qz2cd Qz1c Qz7c Qzf.


Local Opaque evaluate.


Definition insert_tail:=match insert_row with
|Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq _ (Seq _ p)))))=>p
|_=>panLang.Skip end.
Definition final_level_copy:=Assign Local (strlit "level")(Var Local(strlit "next_level")):prog 64.
End Qz2ce.

Module Qz2cf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz4d Qz8f Qz42 Qze7 Qze4 Qze6 Qzd0 Qz67 Qz13.
Definition prefix_scan_guard:=Cmp Lower (Var Local(strlit "i"))(Var Local(strlit "n")):exp 64.
Definition prefix_scan_body:=match function_body guestFn_common_prefix_length with DecCall _ _ _ _ (Dec _ _ _ (Seq (While _ p) _))=>p|_=>panLang.Skip end.
Local Opaque evaluate guest_table.
Lemma prefix_row_return {F} (s t:state 64 F) i v:has_word s(strlit "i") i ->
evaluate(prefix_scan_body,s)=(Some(panSem.Return v),t) ->v=ValWord i.
Proof.
intros I0 E;
unfold prefix_scan_body in E;cbn [function_body guestFn_common_prefix_length body] in E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in E;cbn [evaluate_body] in E.
destruct(eval s _) as [[[w]| | ]|];try discriminate;destruct(negb _).
- rewrite (evaluate_eqn (panLang.Return _)) in E;cbn [evaluate_body eval] in E;rewrite I0 in E;destruct(_<=?_) in E;[injection E as -> _;reflexivity|discriminate].
- rewrite(evaluate_eqn panLang.Skip) in E;cbn [evaluate_body] in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval _ _);[destruct(is_valid_value _ _ _ _)|];discriminate.
Qed.
Lemma prefix_scan_return {F} (s t:state 64 F) n v:has_word s(strlit "n")n ->
evaluate(While prefix_scan_guard prefix_scan_body,s)=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\w2n w<w2n n.
Proof.
remember(clock s) as k eqn:K;revert s K;induction k as [k IH] using(well_founded_induction N.lt_wf_0);intros s -> N0 E.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s _) as [[[w]| | ]|] eqn:G;try discriminate;destruct(bool_decide(w=n2w 0)) eqn:Z;[discriminate|].
destruct(clock s=?0) eqn:K;[discriminate|apply N.eqb_neq in K].
assert(Nz:w<>n2w 0) by(intro Eq;apply (proj2(bool_decide_spec _)) in Eq;congruence).
destruct(lower_true _ _ _ _ G Nz) as (i & bound & I0 & Upper & Less).
change(FLOOKUP(locals s)(strlit "n")=Some(ValWord bound)) in Upper;rewrite N0 in Upper;injection Upper as <-.
destruct(evaluate(prefix_scan_body,dec_clock s)) as [[exit|] u] eqn:R;[destruct exit|];try discriminate E.
all:try solve[injection E as <- _;exists i;split;[exact(prefix_row_return (dec_clock s) u i _ I0 R)|exact Less]].
all:pose proof(evaluate_clock _ _ _ _ R) as Clock;cbn [clock dec_clock set_clock] in Clock;
apply(IH (clock u) ltac:(lia) u eq_refl);[unfold has_word;rewrite(framed_sound (strlit "n") prefix_scan_body eq_refl (dec_clock s) u _ R I);exact N0|exact E].
Qed.

Lemma prefix_scan_result {F} (s t:state 64 F) n v:has_word s(strlit "n")n ->
evaluate(Seq (While prefix_scan_guard prefix_scan_body) (panLang.Return(Var Local(strlit "n"))),s)=(Some(panSem.Return v),t) ->
exists w,v=ValWord w /\w2n w<=w2n n.
Proof.
intros N0 E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(While prefix_scan_guard prefix_scan_body,s)) as [[r|] u] eqn:R.
- injection E as -> _;destruct(prefix_scan_return _ _ _ _ N0 R) as (w & V & B);exists w;split;[exact V|lia].
- apply returned_expression in E;cbn [eval] in E;rewrite(framed_sound (strlit "n") (While prefix_scan_guard prefix_scan_body) eq_refl s u None R I),N0 in E.
exists n;injection E as <-;split;reflexivity.
Qed.
Lemma prefix_min_decl:FLOOKUP guest_table(strlit "min")=Some([(strlit "a",One);(strlit "b",One)],(function_body guestFn_min,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem common_prefix_length_bound {F} (s t:state 64 F) al bl out:
code s=guest_table ->has_word s(strlit "al")al ->has_word s(strlit "bl")bl ->
evaluate(function_body guestFn_common_prefix_length,s)=(Some(panSem.Return out),t) ->
exists w,out=ValWord w /\w2n w<=w2n al /\w2n w<=w2n bl.
Proof.
intros Code Al Bl E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & z & end_ & Args & Look & Call & Tail & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "al");Var Local(strlit "bl")]=Some vs) in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Al,Bl in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Code,prefix_min_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st) in Call end.
assert(A:has_word en(strlit "a")al /\has_word en(strlit "b")bl) by(unfold en,has_word;split;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
change(evaluate(function_body guestFn_min,en)=(Some(panSem.Return val),z)) in Call.
rewrite(min_execution en al bl (proj1 A)(proj2 A)) in Call;injection Call as <- _.
destruct(returned_decl _ _ _ _ _ _ _ Tail) as (i & u & [= <-] & Scan & _).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st) in Scan end.
assert(N0:has_word entry(strlit "n")(select_word true al bl)) by(unfold entry,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(prefix_scan_result entry u _ _ N0 Scan) as (w & Val & B);exists w;split;[exact Val|].
unfold select_word in B;destruct(N.ltb_spec(w2n al)(w2n bl));lia.
Qed.
End Qz2cf.

Module Qz2d0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz4d Qz8f Qz42 Qze7 Qze4 Qze6 Qzd0 Qz67 Qz13.
Import list.
Import Qz2cf Qz8c Qz2cd.
Definition insertion_prefix_args:list(exp 64):=[Var Local(strlit "seg");Var Local(strlit "sl");
Op Add[Var Local(strlit "key");Var Local(strlit "level")];Op Sub[Var Local(strlit "klen");Var Local(strlit "level")]].
Example prefix_decl:FLOOKUP guest_table(strlit "common_prefix_length")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(function_body guestFn_common_prefix_length,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table evaluate.
Lemma insertion_matched_prefix {F} (s u:state 64 F) pc ls rt val seg sl key level klen:
code s=guest_table ->has_word s(strlit "seg")seg ->has_word s(strlit "sl")sl ->
has_word s(strlit "key")key ->has_word s(strlit "level")level ->has_word s(strlit "klen")klen ->
Qz81.entry_call s (strlit "common_prefix_length") insertion_prefix_args pc ls rt ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
exists w,val=ValWord w /\w2n w<=w2n sl /\w2n w<=w2n(klen-level)%w.
Proof.
intros Code Seg Sl Key Level Len (vs & Args & L & Clock) Run.
unfold insertion_prefix_args in Args;cbn [extra.OPT_MMAP eval] in Args;rewrite Seg,Sl,Key,Level,Len in Args.
change(Some [ValWord seg;ValWord sl;ValWord(key+(level+n2w 0))%w;ValWord(klen-level)%w]=Some vs) in Args.
rewrite(proj1 WORD_ADD_0) in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,prefix_decl in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in Run end.
apply(common_prefix_length_bound en u sl (klen-level)%w val Code);[| |exact Run].
all:unfold en,has_word;cbn [set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz2d0.

Module Qz2d1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz4d Qz8f Qz42 Qze7 Qze4 Qze6 Qzd0 Qz67 Qz13.
Import list.
Import Qz2cf Qz8c Qz2cd.
Import Qz2d0 Qz2ce Qz1c Qz65 Qz4a.
Local Opaque evaluate guest_table.
Definition insert_child_arms := match insert_choice with
|If _ _ (Dec _ _ _ (Seq _ (Seq _ (If _ _ (If _ ext branch)))))=>(ext,branch)
|_=>(panLang.Skip,panLang.Skip) end.
Definition insert_extension:=fst insert_child_arms.
Definition insert_branch:=snd insert_child_arms.
Definition extension_matched:=match insert_extension with Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ (If _ p _)))=>p|_=>panLang.Skip end.
Definition branch_descends:=match insert_branch with If _ _ (Dec _ _ _ p)=>p|_=>panLang.Skip end.
End Qz2d1.

Module Qz2d2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz4d Qz8f Qz42 Qze7 Qze4 Qze6 Qzd0 Qz67 Qz13.
Import list.
Import Qz2cf Qz8c Qz2cd.
Import Qz2d0 Qz2ce Qz1c Qz65 Qz4a.
Local Opaque evaluate guest_table.
Import Qz2d1 Qz51 Qz93 Qzf.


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
End Qz2d2.

Module Qz2d3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Qz2cd Qz2ce Qz2d2.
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
End Qz2d3.

Module Qz2d4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz4d Qz8f Qz42 Qze7 Qze4 Qze6 Qzd0 Qz67 Qz13.
Import list.
Import Qz2cf Qz8c Qz2cd.
Import Qz2d0 Qz2ce Qz1c Qz65 Qz4a.
Local Opaque evaluate guest_table.
Import Qz2d1 Qz51 Qz93 Qzf.
Import Qz150 Qz2d3 Qz2d2.


Lemma unbind_remaining {F} k (s t:state 64 F):unbound_key cursor_keys k=true ->pending_remaining t ->pending_remaining(leave_local s t k).
Proof.
intros Good;apply preserve_pending_remaining;intros key H;apply leave_other_local;intros ->.
unfold unbound_key in Good;apply Bool.negb_true_iff in Good.
assert(existsb(fun x=>bool_decide(x=key))cursor_keys=true) by(apply existsb_exists;exists key;split;[exact H|apply bool_decide_spec;reflexivity]);congruence.
Qed.





Lemma words_differ_remaining (level length:word 64):level<>length ->1<=w2n(length-level)%w.
Proof.
intros D;destruct(N.eq_dec(w2n(length-level)%w)0) as [Zero|Nonzero];[|lia].
assert(E:(length-level)%w=n2w 0) by(rewrite <-(n2w_w2n(length-level)%w),Zero;reflexivity).
exfalso;apply D;rewrite <-(WORD_SUB_ADD length level),E,(proj2 WORD_ADD_0);reflexivity.
Qed.
End Qz2d4.

Module Qz2d5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz4d Qz8f Qz42 Qze7 Qze4 Qze6 Qzd0 Qz67 Qz13.
Import list.
Import Qz2cf Qz8c Qz2cd.
Import Qz2d0 Qz2ce Qz1c Qz65 Qz4a.
Local Opaque evaluate guest_table.
Import Qz2d1 Qz51 Qz93 Qzf.
Import Qz150 Qz2d3 Qz2d2.
Import Qz2d4.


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
End Qz2d5.

Module Qz2d6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Qz2cc Qz2b1 Qz2b0 Qze0 Qz42 Qz40 Qz81 Qz11c Qz2cb Qz2 Qz1 Qz88 Qz7e Qz5.
Open Scope N_scope.
Import Ast.
Import Qz3 Qz4d Qz8f Qz42 Qze7 Qze4 Qze6 Qzd0 Qz67 Qz13.
Import list.
Import Qz2cf Qz8c Qz2cd.
Import Qz2d0 Qz2ce Qz1c Qz65 Qz4a.
Local Opaque evaluate guest_table.
Import Qz2d1 Qz51 Qz93 Qzf.
Import Qz150 Qz2d3 Qz2d2.
Import Qz2d4.
Import Qz18 Qz2d5 Qze1 Qz7c Qz207 Qzc Qz10.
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
End Qz2d6.

Module Qz2d7.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz81 Qz7f Qzc7 Qz80 Qz1db Qz1ee Qz7c Qz7e Qz7b Qzb3 Qz207 Qzc Qzb.
Open Scope N_scope.
Import Qz2b1 Qz2b0 Qz2ae Qz28 Qz2 Qz18.
Local Opaque segment_price trie_ops_table ins_cost del_cost fill_cost guest_table evaluate.





Import Qz28f Qz11c.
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
- intros _ F;apply Qz28f.while_no_continue.
- intro H;apply bind_cont_free;exact(IHp H).
Qed.
End Qz2d7.

Module Qz2d8.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz5 Qz81 Qz7f Qzc7 Qz80 Qz1db Qz1ee Qz7c Qz7e Qz7b Qzb3 Qz207 Qzc Qzb.
Open Scope N_scope.
Import Qz2b1 Qz2b0 Qz2ae Qz28 Qz2 Qz18.
Import Qz2d7 Qz1d6 Qz76 Qz1ee Qzb7.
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
End Qz2d8.

Module Qz2d9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Definition insertion_tail:=Seq (While descent_guard insert_row)(panLang.Return(Var Local(strlit "result"))).
Definition insert_decl k n p:=Dec(strlit k)One (Const(n2w n))p:prog 64.
Definition insertion_prologue:=insert_decl "result" 0 (insert_decl "slot" 0(insert_decl "go" 1 insertion_tail)).
Example insertion_prologue_checked:function_body guestFn__mpt_insert_node=insertion_prologue.
Proof. reflexivity. Qed.


Local Opaque insertion_descent_price.



Local Transparent insertion_descent_price.
End Qz2d9.

Module Qz2da.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz2b1 Qz7e Qz2b0 Qz2d3 Qz2d6 Qz2 Qz1 Qzcb Qz61 Qzb6 Qz18 Qz81 Qzc.
Open Scope N_scope.
Import extra.
Import alist.
Import Qz2d8 Qz2d9 Qz40.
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
End Qz2da.

Module Qz2db.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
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
End Qz2db.

Module Qz2dc.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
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
End Qz2dc.

Module Qz2dd.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dc.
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
End Qz2dd.

Module Qz2de.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Open Scope N_scope.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import asm.
Import Qz2dc Qz2dd Qz197.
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
End Qz2de.

Module Qz2df.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alist.
Import Qz17c Qz5 Qz17a Qz3.
Open Scope N_scope.
Import Qz2b5 ProtectedGlobal Qz63 Qze1.
Local Opaque evaluate guest_table.
Fixpoint no_throw_leaf(p:prog 64):bool:=match p with
|Assign _ _ _|panLang.Return _|Skip=>true
|Seq x y|If _ x y=>no_throw_leaf x && no_throw_leaf y
|Dec _ _ _ x=>no_throw_leaf x
|_=>false end.
Lemma no_throw_checked {F} p:no_throw_leaf p=true ->forall(st t:state 64 F) tag thrown,evaluate(p,st)<>(Some(Exception tag thrown),t).
Proof.
induction p;cbn [no_throw_leaf];try discriminate;intros Q st t tag thrown E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
all:try solve[discriminate|destruct(eval st e);try discriminate;destruct(_<=?_);discriminate|destruct(eval st e);try discriminate;destruct(is_valid_value _ _ _ _);discriminate].
- destruct(eval st e) as [x|];[|discriminate];destruct(bool_decide _);[|discriminate];destruct(evaluate(p,_)) as [r u] eqn:B;injection E as -> _;exact(IHp Q _ _ _ _ B).
- apply Bool.andb_true_iff in Q as [A B];rewrite fix_clock_evaluate in E;destruct(evaluate(p1,st)) as [[r|] u] eqn:R;[injection E as -> _;exact(IHp1 A _ _ _ _ R)|exact(IHp2 B _ _ _ _ E)].
- apply Bool.andb_true_iff in Q as [A B];destruct(eval st e) as [[[w]| | ]|];try discriminate;destruct(negb _);[exact(IHp1 A _ _ _ _ E)|exact(IHp2 B _ _ _ _ E)].
Qed.
Definition full_key k p:=call_global_check k (preserves_key k 2) p.
Lemma full_key_kept {F} k p:full_key k p=true ->@global_frame k F p.
Proof. apply(full_globals_sound k _ (preserves_key_sound k 2)). Qed.
Local Opaque full_key no_throw_leaf.
Definition exception_frame {F} k p:=forall (st t:state 64 F) tag val,code st=guest_table ->evaluate(p,st)=(Some(Exception tag val),t) ->
FLOOKUP(globals t)k=FLOOKUP(globals st)k.
Lemma checked_base_frame {F} k p:(no_throw_leaf p ||full_key k p)%bool=true ->@exception_frame F k p.
Proof.
intros OK st t tag val C E;apply Bool.orb_true_iff in OK as [No|Keep].
- exfalso;exact(@no_throw_checked F p No st t tag val E).
- exact(@full_key_kept F k p Keep st t _ C E).
Qed.
Fixpoint before_exception (fuel:nat) k (p:prog 64):bool:=
if no_throw_leaf p || full_key k p then true else match fuel with
| O=>false
| S remaining=>match p with Dec _ _ _ b=>before_exception remaining k b
|Seq a b=>full_key k a && before_exception remaining k b|_=>false end end.
Lemma before_exception_sound {F} fuel k p:before_exception fuel k p=true ->@exception_frame F k p.
Proof.
revert p. induction fuel as [|d IH].
- intro p. cbn [before_exception]. destruct(no_throw_leaf p ||full_key k p)%bool eqn:Base.
+ intro Q;exact(@checked_base_frame F k p Base).
+ intros Q;discriminate Q.
- intro p. cbn [before_exception]. destruct(no_throw_leaf p ||full_key k p)%bool eqn:Base.
+ intro Q;exact(@checked_base_frame F k p Base).
+
destruct p;try solve[intros H;discriminate H].
* intros Q st t tag val C E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval st e) as [x|];[|discriminate];destruct(bool_decide _);[|discriminate];destruct(evaluate(p,_)) as [r u] eqn:B;injection E as -> <-;exact(IH p Q (set_var m x st) u tag val C B).
* intros Q st t tag val C E;apply Bool.andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st)) as [[r|] u] eqn:R;pose proof(full_key_kept k _ A st u _ C R) as G;[injection E as -> <-;exact G|].
rewrite(IH p2 B u t tag val (eq_trans(evaluate_code_invariant _ _ _ _ R) C) E);exact G.
Qed.
Definition arena_fields:=map strlit ["heap_ptr";"frame_mem_ptr";"scratch_ptr"].
Definition arena_functions:=map strlit ["mem_init";"alloc";"heap_release";"scratch_alloc";"scratch_release";"frame_mem_alloc";"frame_mem_release"].
Definition exception_fields f:=match FLOOKUP guest_table f with Some(_, (p,_))=>forallb(fun k=>before_exception 8 k p)arena_fields|None=>false end.
Example writer_exceptions_checked:forallb exception_fields arena_functions=true.
Proof. vm_compute;reflexivity. Qed.
Theorem writer_exception_arenas {F} (st t:state 64 F) f ps p rt tag x:
List.In f arena_functions ->FLOOKUP guest_table f=Some(ps,(p,rt)) ->code st=guest_table ->guest_arenas st ->
evaluate(p,st)=(Some(Exception tag x),t) ->guest_arenas t.
Proof.
intros I L C (hp & fp & sp & (Hp & Fp & Sp) & Order) E.
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f) in All;[|exact I].
unfold exception_fields in All;rewrite L in All;rewrite forallb_forall in All.
assert(Kept:forall k,List.In k arena_fields ->FLOOKUP(globals t)k=FLOOKUP(globals st)k)
by(intros k In;exact(before_exception_sound 8 k p (All k In) st t tag x C E)).
exists hp,fp,sp;split;[unfold arena_pointers;rewrite !Kept by (cbv [arena_fields List.map List.In];tauto);auto|exact Order].
Qed.
End Qz2df.
