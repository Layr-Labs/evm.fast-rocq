From Candidate Require Import ProofBatch0084 ProofBatch0085 ProofBatch0054 ProofBatch0006 ProofBatch0066 ProofBatch0058 ProofBatch0007 ProofBatch0034 ProofBatch0000 ProofBatch0082 ProofBatch0004 ProofBatch0056 ProofBatch0003 ProofBatch0002 ProofBatch0021 ProofBatch0039 ProofBatch0013 ProofBatch0057 ProofBatch0062 ProofBatch0033 ProofBatch0046 ProofBatch0001 ProofBatch0023 ProofBatch0012 ProofBatch0040 ProofBatch0011 ProofBatch0045 ProofBatch0083 ProofBatch0036 ProofBatch0035 ProofBatch0055 ProofBatch0061 ProofBatch0024 ProofBatch0037 ProofBatch0038 ProofBatch0029 ProofBatch0044 ProofBatch0010 ProofBatch0052 ProofBatch0048 ProofBatch0047 ProofBatch0005 ProofBatch0053 ProofBatch0049 ProofBatch0026 ProofBatch0051 ProofBatch0075 ProofBatch0032 ProofBatch0018 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0031 ProofBatch0025 ProofBatch0043 ProofBatch0080 ProofBatch0077 ProofBatch0072 ProofBatch0070 ProofBatch0079 ProofBatch0008 ProofBatch0027 ProofBatch0009 ProofBatch0030 ProofBatch0041 ProofBatch0081 ProofBatch0063 ProofBatch0074 ProofBatch0059 ProofBatch0067 ProofBatch0078 ProofBatch0069 ProofBatch0064 ProofBatch0076 ProofBatch0060 ProofBatch0073 ProofBatch0068 ProofBatch0071 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith.
From Galette.HOL.src.combin Require combin.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz1d80.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qz1cd0 Qz1d7f Qz1d7c Qz1d7e Qzdff Qzdb Qz13ce Qzfad Qze5 Qz45f Qz17 Qz1bdc Qz90 Qzed6 Qz7e Qz51 Qz5.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Definition metered_call f:=neutral_stack_call f || bool_decide(f=strlit "charge_gas").

Theorem metered_phrase {F} stmt(s t:state 64 F) ev rec fuel r:
checked_effects(effect_function metered_call fuel)stmt=true ->mapped s ->frame_record ev ->
w2n rec+104<=w2n ev ->aligned_stack s ev rec ->evaluate(stmt,s)=(r,t) ->launch_flow r ->
metered_stack s t ev rec.
Proof.
intros Static M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>metered_stack s x ev rec).
assert(Transport:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _;exact(metered_data s x y ev rec Eq). }
refine(checked_effects_sound stmt s P Transport _ (checked_function_invocation stmt s P Transport metered_call _ M fuel) M stmt Static s r t (reached_root _ _) (conj Live (N.le_refl _)) Run Flow).
intros site f args Test Here;apply(metered_writer stmt s ev rec M Fr Gap site f args);[|exact Here].
unfold metered_call in Test;apply orb_true_iff in Test as[T|T];[now left|right;now apply bool_decide_spec in T].
Qed.

Lemma metered_fields {F}(origin x y:state 64 F)ev rec:
metered_stack origin x ev rec ->executing_stack_state y ev rec ->
(forall i,i=32 \/i=64 \/i=192 ->gas_cell y ev i=gas_cell x ev i) ->
metered_stack origin y ev rec.
Proof.
intros ((_ & L) & B) W Keep;split;[exact(conj W(len_aligned_keep x y ev L (Keep 32 (or_introl eq_refl))))|].
rewrite(spendable_fields x y ev (Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact B.
Qed.

Lemma metered_chain {F}(x y z:state 64 F)ev rec:
metered_stack x y ev rec ->metered_stack y z ev rec ->metered_stack x z ev rec.
Proof. intros(_ & B)(L & C);exact(conj L(N.le_trans _ _ _ C B)). Qed.

Example selfbalance_fee_checked:checked_effects(effect_function metered_call 2)balance_fee=true.
Proof. vm_compute;reflexivity. Qed.
Example selfbalance_tail_checked:checked_effects(effect_function metered_call 3)balance_tail=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1d80.

Module Qz1d81.
Import asm.
Import Qz2a0.
Import Qz4b.
Import Qz60f Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz7e Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz51 Qz17.
Import Qz1a3 Qz1d.
Import SourceSemantics.
Import Qz1cce Qz1cd1 Qz1cb5 Qz1d6a Qz13a3 Qz1c9a Qz1cad Qz45b Qze5 Qzf23 Qz11f8 Qzf1e Qz11d3 Qz1192 Qzdfe Qz436 Qz9ff Qz22 Qz2ff Qzdb Qzd8a Qz11da.
Local Opaque evaluate guestAst guest_table.

Import Qz1d6c Qz441 Qz43c Qz2f4 Qz62f Qz5f Qzf85 Qz1cd7 Qz11bc Qzf6c Qz18a Qz684 Qz50 Qz162.
Import extra.
Import Qzf69 Qz94d Qz1a6 Qzed7 Qz1b92 Qz1c15 Qz1a5 Qz1be5 Qz1a2 Qz4fa Qz4e9 Qz464 Qz11d3.

Import Qz1d71 Qz1d72 Qz1cce Qze7e Qz45f Qz93e Qzdff Qzed6 Qz437 Qz115a Qz946 Qz1cb5 Qzdea.

Import Qz1d78 Qz1d79 Qz944 Qz11a8 Qz113c Qz31f.
Definition copy_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[panLang.Var Local(strlit "cost")].
Definition copy_warm:=warm_local(strlit "acc").
Definition copy_prefix(q:prog 64):=copy_bindings(panLang.Seq copy_charge(panLang.Seq copy_warm q)).
Lemma copy_warm_stops {F}(s t:state 64 F)o:mapped s ->evaluate(copy_warm,s)=(Some o,t) ->finish_or_error(Some o) ->False.
Proof.
intros M E Fl;destruct o as[| | | |v|tag ex|evt];try solve[cbn in Fl;contradiction].
- exact(standalone_no_return s t _ _ v E).
- change(tag=strlit "EvmErr")in Fl;subst tag.
assert(Q:evm_free evm_quiet_fn copy_warm=true)by(vm_compute;reflexivity).
exact(evm_free_sound(copy_warm,s)(proj1 M)Q _ _ E ex eq_refl).
Qed.

Definition writer_seen {F} main(h:state 64 F)ev f:Prop:=
exists q s args p ls rt rv z,reached main h q s /\calls_here q f args /\
Qz7e.entry_call s f args p ls rt /\evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\
forall i,i=16 \/i=24 \/i=32 \/i=40 \/i=64 ->gas_cell z ev i=gas_cell s ev i.

Import Qz1d7f Qz1d80 Qzfad.

Theorem copy_charge_reads input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(copy_prefix q)h ->placed_frame_buffer h ev ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\placed_frame_buffer t ev /\(len_aligned h ev ->metered_stack h t ev rec) \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\placed_frame_buffer u ev /\guest_arenas u /\
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u /\(len_aligned h ev ->metered_stack h u ev rec) /\
has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros D start Root Buf Bh U P Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:len_aligned h ev ->metered_stack h h ev rec)
by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(copy_binding_reads h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)
as[(Done & (K & _) & Bt)|(u3 & l3 & c & S3 & M3 & Buf3 & B3 & (K3 & _) & A3 & C3 & R3 & F3)].
{ left;split;[exact Done|split;[exact Bt|]];intro Al;exact(metered_fields h h t ev rec (Gh Al) (proj1(proj1(proj1(proj2 Done)))) K). }
assert(G3:len_aligned h ev ->metered_stack h u3 ev rec)
by(intro Al;exact(metered_fields h h u3 ev rec (Gh Al) (proj1(proj1(proj1(proj2 B3)))) K3)).
assert(Fee:checked_effects(effect_function metered_call 2)copy_charge=true)by(vm_compute;reflexivity).
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;split.
2:{ split.
{ change(placed_frame_buffer(state_frame t)ev);rewrite F3.
exact(proj2(buffered_phrase copy_charge u3 l3 ev rec 2 _ Cc M3 Fr(conj(proj1 LF3)Buf3)E Lf)). }
intro Al;apply(metered_data h l3 t ev rec (f_equal (@memory_globals _) F3)).
exact(metered_chain h u3 l3 ev rec (G3 Al)(metered_phrase copy_charge u3 l3 ev rec 2 _ Fee M3 Fr Gap (proj1(G3 Al)) E Lf)). }
apply(bal_inv_frame h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(balance_phrase h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_charge 2 _ Cc M3 B3 E Lf). }
pose proof(checked_stack_keep u3 u4 h root stack ev rec tail l bs tx msg fence first copy_charge 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(indexed_stack_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow copy_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "acc")c)by(unfold has_word in *;rewrite(keeps_local_sound _(copy_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(copy_warm_stops u4 l3 o M4 E5 Good). }
assert(WarmSite:reached Qz1d.entry_call start copy_warm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(warm_charge_arenas start u4 lower (strlit "acc") M0 (declaration_base _ _ _ D) U P WarmSite ltac:(lia))as Arena.
destruct(balance_warm_reads u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
pose proof(proj2(buffered_phrase copy_charge u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(returning_local_call u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists copy_warm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;rewrite <-(f_equal (@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(metered_fields h u4 u5 ev rec _ (proj1(proj1 I5)) ltac:(intros i I;apply High5;lia)).
exact(metered_chain h u3 u4 ev rec (G3 Al)(metered_phrase copy_charge u3 u4 ev rec 2 None Fee M3 Fr Gap (proj1(G3 Al)) E Logic.I)).
Qed.

Definition copy_after_code:prog 64:=
(panLang.Seq
(panLang.If (Cmp NotEqual (panLang.Var Local (strlit "n")) (panLang.Const (n2w 0)))
(panLang.DecCall (strlit "ms") One (strlit "sat_word") [(panLang.Var Local (strlit "mstart"))]
(panLang.DecCall (strlit "cs") One (strlit "sat_word") [(panLang.Var Local (strlit "cstart"))]
(panLang.Call (Some (None, ( None))) (strlit "buffer_read") [(RField 0 (panLang.Var Local (strlit "code"))); (RField 1 (panLang.Var Local (strlit "code"))); (panLang.Var Local (strlit "cs")); (panLang.Var Local (strlit "n")); (Op asm.Add [(panLang.Load One (Op asm.Add [(panLang.Var Global (strlit "ev")); (panLang.Const (n2w 24))])); (panLang.Var Local (strlit "ms"))])])))
panLang.Skip)
(panLang.Seq
(panLang.Call (Some (None, ( None))) (strlit "pc_add") [(panLang.Const (n2w 1))])
(panLang.Return (panLang.Const (n2w 0))))).
Definition copy_after_warm:prog 64:=
panLang.Seq (panLang.Call(Some(None,None))(strlit "extend_memory")[RField 1 (panLang.Var Local(strlit "x"))])
(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]copy_after_code).
Lemma copy_prefix_shape:function_body guestFn_op_extcodecopy=copy_prefix copy_after_warm.
Proof. reflexivity. Qed.
End Qz1d81.

Module Qz1d82.
Import asm.
Import Qz2a0.
Import Qz4b.
Import Qz60f Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz7e Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz51 Qz17.
Import Qz1a3 Qz1d.
Import SourceSemantics.
Import Qz1cce Qz1cd1 Qz1cb5 Qz1d6a Qz13a3 Qz1c9a Qz1cad Qz45b Qze5 Qzf23 Qz11f8 Qzf1e Qz11d3 Qz1192 Qzdfe Qz436 Qz9ff Qz22 Qz2ff Qzdb Qzd8a Qz11da.
Local Opaque evaluate guestAst guest_table.

Import Qz1d6c Qz441 Qz43c Qz2f4 Qz62f Qz5f Qzf85 Qz1cd7 Qz11bc Qzf6c Qz18a Qz684 Qz50 Qz162.
Import extra.
Import Qzf69 Qz94d Qz1a6 Qzed7 Qz1b92 Qz1c15 Qz1a5 Qz1be5 Qz1a2 Qz4fa Qz4e9 Qz464 Qz11d3.

Import Qz1d71 Qz1d72 Qz1cce Qze7e Qz45f Qz93e Qzdff Qzed6 Qz437 Qz115a Qz946 Qz1cb5 Qzdea.

Import Qz113c Qz1c0b Qz1bb9 Qzf95 Qz13d6 Qz13d2 Qze5f Qz11f6 Qz31f Qz461.
Lemma copy_expand_reads {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv:
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->mapped x ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t /\
placed_frame_buffer t ev /\guest_arenas t.
Proof.
intros site Cs Root M (N & (Xx & Res & Ox) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
destruct(extend_reserved_invocation start x site root stack ev rec tail l bs tx msg fence first Cs Root M N
site args(conj eq_refl eq_refl)x expand_body ls rt _ t (reached_root _ _)
(conj(conj Xx Res)(conj Bf Ba))Enter Body Logic.I)as((Xt & Rt) & Bt & At).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1d.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
split;[|exact(conj Bt At)].
split;[exact N|split;[split;[exact Xt|split;[exact Rt|]]|]].
- intros addr A;rewrite(Hz addr);[exact(Ox addr A)|..].
+ destruct A as([(off & L & ->)|Hi] & _);[rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(executing_stack_floor x ev rec Sx);lia].
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[split;[exact(proj1 Sz)|]|exact(lookup_handles_heap_words x t bs pl rows n bo arr tx log builder msg fence first Handles K Dom Be Low)].
apply(linked_driver_heap_words x t bs pl rows n bo arr tx log builder msg fence first ev a b Links K Dom Be Low).
intros off Cases;unfold gas_cell;apply Hz;
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;
change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);
rewrite !frame_slot_offset in * by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz1d82.

Module Qz1d83.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import panLang.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70 Qzd63.
Import Qz113c Qz351 Qz4ca.
Import Qzf17 Qzd6c Qzf73 Qzded Qz161.
Import Qz9fd Qzd66 Qze51 Qzdea.

Import Qz9f7 Qzf80 Qze1d Qzd6b.
Import Qz1153 Qz1154.
Import Qz1155.
Import Qze58 Qzefa Qzefd Qzf76 Qzf81 Qzf78 Qze55 Qzc30.
Import Qz1158 Qz6b5.
Import Qz1159.
Import Qz1184.
Import Qzd62.
Import Base.
Import words alignment.
Import panSem.
Import Qzd6b Qz6b5 Qz6b3 Qzd63 Qzdea Qzd6c Qz67b Qz9fd Qz6b0 Qz162 Qzd66 Qz889 Qz4b.
Import SourceSemantics Parameters.
Import Qz9b7 Qz319 Qz2f5 Qz437 Qz436 Qz22 Qz1ad Qz31c Qz1182 Qz43d Qz17 Qz9e3 Qz60f Qz19d Qz31f Qz7e Qzc77 Qz1171 Qzd6c Qz5 Qz1181 Qz1d Qz162 Qzd75 Qzde6 Qzd0d Qz4b Qzd19.
Import Qz67b.
Import SourceSemantics.
Import Qzcec Qz9b7 Qzd18 Qz9e3 Qz942 Qz890 Qzc97 Qzaea.
Import Qz186e.
Import Qz6b3.
Import Qzd63.
Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qzb34 Qzb1e.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Qz99a Qz99c Qz5f2 Qz9b3 Qz7 Qz17.
Import Qz1a3 Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz19b Qz162 Qz4b Qz31f Qz316.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6af Qz6b1 Qz6b0 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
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
Import Qzd5e Qz9fd Qzced Qzcda Qzd5f Qzd54 Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4 Qz9f7.
Import Qzd61 Qzd64 Qzd66.
Import Qzd67 Qzd68 Qzc30 Qzd6a.
Import Qzd6b.
Import Qzd77.
Import Qz67b Qzd6c Qz9fa Qzd78.
Import Qzde9.
Import Ast HostMemory.
Import Qz185f Qz2a0 Qz3 Qz1 Qz437 Qz436 Qz22 Qz1176 Qz17 Qz2ff Qz60 Qzf17 Qz50 Qz51 Qz7e Qzc2c Qza12 Qz1a3 Qzdea Qzd6c Qz5 Qz1181 Qzae9 Qz1d Qz162 Qzde9 Qz4b Qz1a2.
Import asm.
Import Qzc Qz10 Qz4f3 Qz4f8 Qz7f Qz7.
Import Qzda Qz152 Qz2cd Qz94b Qz508.
Import Qz3fb Qz180 Qz4d Qz4c Qz64 Qz1b Qz3e.
Import Qz95d Qz253 Qz25a Qz49 Qz8c Qz58 Qz254.
Import Qz96d Qz259 Qz2c8 Qz52 Qz507 Qz2b0 Qz2e4 Qz19b Qz1c8 Qz249 Qz4d0 Qz321 Qzdf2 Qz1a2.
Import Qzdf3.
Import Qzdf4 Qzd97 Qzd96 Qz19d Qz1a3 Qz5f Qzd91 Qz153 Qz22 Qz2b4 Qz4b7 Qz2b2 Qzdf1 Qz1d Qz2f0.
Import Qzdf5 Qzdf0.
Import Qz4aa Qzdf7 Qzdc7 Qzdbf.
Import Qz2a5 Qz150 Qzef7 Qzeba Qzef9 Qzdf8 Qzf4f Qzf50 Qzf1e Qzdc8 Qzf52 Qz2f5 ProtectedGlobal.
Import Qzf5f Qzf23 Qzf5e Qzf62 Qz2b9.
Import Qzf63 Qzd8e.
Import Qzf61 Qzf60 Qzf42.
Import Qzf66.
Import Qz51.
Import Qzf6a Qz971 Qz473.
Import Qzf68 Qzf54 Qz255 Qz191 Qz248 Qzf65.
Import Qzf6b Qz2bf Qzf6c Qzf6e Qz461.
Import Qze1e Qze48 Qzf73 Qze55 Qz161 Qzd68 Qz4ab Qzd8a.
Import Qzf77 Qzefa Qze49 Qz9fa Qzc30.
Import Qze20 Qzf79.
Import Qze58 Qzf7a Qzf78 Qzf12 Qzf11 Qzf13 Qz562.
Import Qzf80.


Import Qz6b5 Qzdb Qz46 Qz183 Qz63 Qz9fd Qz162 Qz889 Qze1d.
Import Qzf81.
Import Qz2a0 Qz3 Qz1 Qz17 Qz1aa4 Qz2ff Qz7e Qz50 Qz5 Qz6b0 Qz4b.
Import Qz994.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import Qzd64 Qzd63 Qzd65 Qz993.
Import Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzded Qzd66.

Import Qzdfb.
Import Qzf0d Qz843.
Import Qz116f.
Import Qzefd Qz1164 Qz1168.
Import Qze90 Qzd6b.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import Qzde7.
Import Qze64 Qzdfa Qzcfa.
Import Qze91 Qze92 Qzde8 Qzdfe Qzcf9 Qzce2 Qzced Qze66 Qzdf9.
Import Qz684.
Import Qzea8 Qzdfc Qzea9 Qzeb6 Qz4c6.
Import Qzeb8 Qz6de Qze5 Qzefc Qzf0a Qz115c Qz115d Qzeff Qz114d Qzf19 Qz115e Qzf16.
Import Qzd6c Qzdea Qz9ec Qz115b Qz1157 Qz1155 Qzf17.
Import Qz1159 Qze93.
Import Qz1158 Qz116c.
Import Qz116d Qz116e Qz1170.
Import Qz118a Qz115a Qz1189 Qz118e.
Import Qz1190 Qz1191 Qz1161.
Import Qz1192 Qz115f Qz1194 Qzf76.
Import Qz116a Qz1163 Qz1162 Qze14.
Import Parameters SourceSemantics.
Import Qz5 Qz3 Qzf0b Qzd78 Qz1958 Qz1957 Qzc30 Qzd6b Qz889 Qz6b5 Qz16e9 Qz46 Qz183 Qzdb Qzd6c Qz9fd Qz9f7 Qz6b0 Qz67b Qz162 Qz4b Qz680 Qz15f0.
Import Qz1162 Qz1164 Qz1163 Qz1168 Qze1d.
Import Qz1170 Qz116f Qz1159 Qz1153 Qz1195 Qz116a Qz1169 Qz1a51 Qz1aa5 Qz1aa6.
Import Qzf81 Qz1158 Qz116e Qz1aa8 Qz116c Qzf17.
Import Qzdea Qzde9 Qz1aa9 Qz1aaa Qz1aa7.
Import extra.
Import Qz51 Qz52 Qz3e Qz39b Qz2f9 Qz4c Qz46 Qz15d Qz3a7 Qz5f7 Qz70 Qz4d.
Import Qz1c8 Qz634 Qz63a Qz5f5 Qz638 Qz60f Qz5f2.
Import Qz63c Qz63b Qz5f6.
Import Qz1a3 Qz63d Qz650 Qz651 Qz64b Qz5c4 Qz161 Qz186 Qz17c.
Import Qz652 Qz654 Qz653.
Import Qz655 Qz525 Qz5e0.
Import Qz5c6 Qz5c5 Qz562.
Import Qz656.
Import Qz5d0.
Import Qz658 Qz52c Qz5ce.
Import Qz65e Qz65d.
Import Qz65f Qz664.
Import Qz665 Qz67d Qz67a.
Import Qz67e Qz15c Qz66d.
Import Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz681 Qz69c Qz69a Qz68e Qz696.
Import Qz69d Qz684 Qz5d1 Qz685 Qz69e.
Import Qz6af Qz183.
Import Qz6b0.
Import Qz7f Qz6b1 Qz6ad Qz6ae.
Import Qz6b2 Qz6b3 Qz6b4 Qz657.
Import Qz6b5 Qz682 Qzdb.
Import Qz9c9 Qz9ca.
Import Qz9cb Qz248 Qz2c8 Qz9b2 Qz321 Qz400 Qz5f Qz72.
Import Qz9cd Qz9e5 Qz9cc Qz99a Qz436 Qz2ff Qz4da.
Import Qz9e6 Qzc17 Qz5ea.
Import Qzce8 Qz9bc Qz5d6 Qz9c0.
Import Qzce9.
Import Qzcea Qz890 Qz9e3 Qzceb Qzaea.


Import Qzcec Qz1171.
Import Qz11a0 Qz1aac Qz1aad Qz1aab Qz1aaa Qz1aa7 Qz1aa8 Qz1aa9 Qzdea Qzde9 Qz116e Qz116c.

Import Qze92 Qzdfc Qzd0d Qzd19 Qzea3 Qz6de Qz4c6 Qz67b.
Import Qz1183 Qzd6c Qz1158 Qz1157 Qz1155 Qzf17.
Import Qz1159 Qz115a Qz1185 Qz1188.
Import Qz1aae Qz1aa3 Qz1aaf Qzf76.
Import Qz13bb.
Import Qz5 Qz3 Qz4b Qz162 Qz159 Qz79b Qz5d2 Qz3ac Qz1a2.
Import Qz954 Qz510 Qz195 Qz60 Qz2a0 Qz40a.
Import Qz2f5 Qz9ee Qzcde Qzcdf Qzc6c Qz356.
Import Qzb06.
Import Qz19d Qz1d Qz437 Qz17 Qzeb4 Qz461.
Import Qz7e Qz191 Qz3c Qz63 Qz50 Qz1.
Import Qz1ab1 Qz1ab0 Qzeb5 Qza12 Qzae9 Qz186f Qz946.
Import option.

Import Qz2a5 ProtectedGlobal Qz38f Qz2a3 Qz51 Qz10.
Import Qz977 Qz119c Qz119b.
Import Qz4b Qz63 Qz5 Qz1.
Import Qz94 Qz49 Qz4a Qz2f9 Qz356 Qz72 Qz17.
Import Qz3.
Import Qz357 Qz3c Qz95 Qz105 Qz77.
Import Qz358 Qz359 Qz7e Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qzc Qz7b.
Import Qz387 Qz8c Qz249.
Import Qzd7 Qze6 Qz3b6.
Import Qz3e.
Import alist.
Import panProps.
Import Qz60 Qz37f Qz386 Qz61 Qz2.
Import Qz3b7.
Import Qz3b8 Qz3b9.
Import Qz123 Qz7 Qz77 Qz31 Qz29f Qz3ae Qz51 Qz33d.

Import Qzca Qz3bc Qz75 Qz3bb.
Import Qz3bd Qz3bf Qz3be Qz3c0 Qz3c1.
Import Qz3c2.
Import Qz3c3 Qz3c4 Qz3c5.
Import Qz3c6.
Import Qz3c7 Qz3c8 Qz37e Qz2a5.
Import Qz3c9 Qz3cc Qz9a.
Import Qz3ce Qz3cd Qz3cf Qz3d0 Qz191 Qz342 Qz33c Qz5f.
Import Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427.
Import Qz431 Qz434 Qz432 Qz1d Qz22 Qz437.


Import Qz43d Qz43c Qz4cb Qz3a5.
Import Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import Qz2f5 Qz319.
Import Qz31a Qz31b Qz31c Qz31d Qz31e.
Import Qz31f Qz316 Qz317 Qz318 Qz2f4.
Import Qz1a3 Qz5d4 Qz5d5 Qz5e0 Qz5dd Qz5df Qz5d3.
Import Qz5e2 Qz436 Qz435 Qz43a.
Import Qz74c Qz1a2 Qz400 Qz5dc Qz5db.
Import Qz78e Qz9cc.
Import Qza02 Qz384 Qz19f.
Import Qz5da Qz5d9 Qz43b Qza0a.
Import Qzd7 Qza8 Qz63 Qz1f Qz153 Qz3e.
Import Qz18 Qz131.
Import Qz155 Qz14e Qzd8.
Import Qz156 Qz3d.


Import Qz169.
Import Qz158 Qz7b Qzf Qzc Qz10 Qz6f.
Import Qz16a Qz7e Qz16b.

Import Qz150.
Import Qz579 Qz578 Qz535.
Import Qz162 Qz5cf Qz4b Qz170 Qz17f Qz15f Qza4 Qz4c Qz4d Qz7f Qz1 Qz8c Qze5 Qz17e Qz93 Qz183 Qz67b Qzdb Qz64 Qz46 Qz15b Qz49 Qz3c Qz5 Qz3 Qz328 Qz16e9 Qz1ac1 Qz15a Qz157.
Import Qz17b Qz15e Qz644 Qz181 Qz1b Qz989.
Import Qz645 Qz519 Qz5ab Qz51b Qz16e7 Qz16e6 Qz1ab2 Qz16e8 Qz17d Qz182 Qz1ab9 Qz51c Qz159 Qz56b Qz17c Qz17 Qz15c Qz5a3 Qz59b Qz189 Qz176 Qz179 Qz554 Qz50 Qz1ac2 Qz53b Qz154 Qz16f Qz1ac0.
Import Qz1ac5 Qz1ac4 Qz5d1 Qz40a Qz1ab3 Qz161 Qz1ab6 Qz1ac3 Qz544 Qz65e Qz660 Qz2ff Qz1abc Qz1ab4 Qz1abb.
Import SourceAllocation.
Import Qz1aeb.
Import Qz1aef.
Import Qz1af0 Qz1ac5 Qz1b0e.
Import Qz657.



Import Qzd89 Qzd8d Qz2a3.
Import Qzdef Qzd77.


Import Qzed4 Qzdfe Qz106 Qze2.
Import Qzed2.
Import Qzedf Qzedd.

Import Qzf1e Qzf1f Qzf22.

Import Qz13c2 Qz13c3.
Import Qz13ca.
Import Qz2db.

Import Qzed8.
Import Qzed7 Qz504 Qz502.
Import Qz4f2 Qz4ed Qz4f3 Qz4f1 Qz4f0.

Import Qzf61.
Import Qzfae Qz13c8.
Import Qz13c9 Qzed3 Qzf20 Qzed9 Qz4f4 Qzf21.




Import Qzde9.




Import Qzf02 Qz50d Qz509 Qz718 Qz50b Qzf03 Qz50e.



Import Qz710 Qz711 Qz71a.
Import Qz13d4 Qz13d5.
Import Qz19b7.
Import Qz6b5 Qz889 Qzd6b Qzc30 Qzd6c Qz11fa Qzdea.
Import Qz1b91.

Import Qz1c16.
Import Qz71.
Import Qz1c22 Qz1c19 Qz1c13 Qz2f9 Qz1853 Qz1c21 Qz1c18 Qz1b2b Qzfb8 Qz1250 Qz45.
Import Qz1c0a.
Import Qz1c26 Qz1793.
Import Qz1c31 Qz1c36 Qz1c38 Qz1c32 Qz254.

Import Qz1c37 Qz47e Qz2d7 Qz1c35 Qz253 Qz1b92.


Import Qzfc9 Qz1be Qz1569 Qz1bb9 Qz1a4 Qzf95.
Import Qz1c39.
Import Qz1c3c.

Import Qz11f8 Qz11f6.
Import Qz1c3d Qze7a Qz1c3e.
Import Qz11a8 Qz11aa.
Import Qz1b16 Qz1b13 Qz4eb.

Import Qzf05 Qzf00.
Import Qzf08 Qzf41 Qzf40.
Import Qz1218 Qzd8c Qz4ab.
Import Qz13c4.
Import Qz13c5 Qz13c7.
Import Qz13cf.
Import Qz13d3 Qz13c1 Qzf.
Import Qz13ea Qz13eb.
Import Qz13ec Qz13fa Qz1401 Qzf2b.
Import Qz1b17 Qz1b18 Qz13ee Qz1402 Qz2df Qz2d9 Qz2da.


Import Qz1c3f Qz1b0a Qz67b.
Import Qzf43 Qz60f.

Import Qz1c42 Qz1140.
Import Qzf5e Qzf23.
Import Qz11d3 Qz1908 Qze5f.
Import Qz1c2d Qz1c45 Qzdc8.
Import Qz1c46 Qz1c4b Qz13af Qz1b8e Qz13ae.
Import Qz1c4c Qz1b33.
Import Qz1c30 Qzf68 Qz96d Qz2b0.


Import Qz1ca1 Qz1ca0.
Import Qz458 Qz9df.
Import Qzc Qz10.
Import Qz2c4.
Import Qz1c52 Qz250 Qz1ad0 Qzf0a Qz1217 Qz1af8.
Import Qz1c54 Qz1208.
Import Qz1bec.
Import Qz1bd8 Qz1bd7.

Import Qz1be8.
Import Qz1c55 Qz1b9f Qzf0b Qz1a51.
Import Qz1bfe Qz1bae.
Import Qz1c57 Qz1c56 Qz9ec.
Import Qz1bfd Qz1c59 Qz62f.
Import Qz1c09 Qz1c6b.
Import Qz1c0b Qz1bbf.
Import Qz1c12.
Import Qz1c11.
Import Qz1c72.
Import Qz1c98 Qz1c97 Qz1c96.
Import Qz1c24 Qz1c23 Qz1c17 Qz1c14 Qz100d.
Import Qzf56.
Import Qzf54 Qzf59.
Import Qzf5a.
Import Qz1b03 Qz1b00 Qz1afd Qz1af6 Qz1b06 Qz162 Qz1b8f Qz1b08 Qz1957 Qz1425 Qz1b1a.

Import Qz1b66 Qz463 Qz1100 Qz13bf.
Import Qz1b1c Qzeed Qz1b69.
Import Qzed0.
Import Qz1b1d Qz1b25 Qz351 Qzee9 Qz440 Qz2f4 Qz444 Qz117c Qz322 Qz942 Qz2ee.
Import Qz1b6b.
Import Qz1b6a.

Import Qz1b24.
Import Qz83a Qz96c Qz6d1 Qz4ac.
Import Qz1b67 Qzef7 Qz4b7 Qz2b4 Qzeba Qz4ea Qz39b Qz950 Qzede.

Import Qzd8e Qzf5b Qzee0 Qz198.

Import Qzf53.
Import Qz9b0.

Import Qz259 Qz7 MessageFields.

Import Qz946 Qz31c Qz96b.
Import Qz1b09 Qz1b68 Qz1c4e Qz1b12.

Import Qz1b0f Qz1ab6 Qz1aec Qz1ab4 Qz1ac6 Qz1ac4 Qz16e7 Qz17c Qz183 Qz40a Qz4b.
Import Qz13a3.
Import Qz1c9b Qz1c40 Qz1c4d Qz1c99 Qz1b90 Qz1c9c.
Import Qz1c9e Qz16ba Qzecc Qz1965.
Import Qz255 Qz1b19.

Import Qz1c41.
Import Qz971 Qz191.
Import Qz95d Qz8c Qz944.
Import Qz100e Qz8cb Qz1ca4 Qz392.


Import Qz1c3a Qz481 Qz482 Qz483 Qz256 Qz123d Qz2c8 Qzd95.
Import Qz1ca3 Qz248.
Import Qz1c9f Qz1c3b Qz1ca6 Qz131 Qz2a0 Qz1c8 Qzdf8.


Import Qz315.
Import Qz316.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326 Qz1d.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e.
Import Qzd7 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz2f0.
Import Qz355 Qz449.
Import Qz34d.
Import Qz151 Qz150.
Import Qz44b Qz44d.
Import Qz450 Qz44f.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz455.
Import Qz459 Qz45a Qz457 Qz454 Qz50.

Import Qz45b.
Import Qz2f5 Qz19e Qz2b7 Qz44e.
Import Qz45c Qz451 Qz90 Qz1bf.
Import Qz45d.

Import Qz45f.
Import Qz460.
Import Qz46f.
Import Qz470.
Import Qz471 Qz472.
Import Qz473 Qz475.
Import Qz2c1.
Import Qz2bf Qzd9 Qz2ce.
Import Qz479.
Import Qz47b Qz47c Qz2be Qz2bc Qz44a.
Import Qz47d.
Import Qz47f.
Import Qz488 Qz352 Qz2f1.
Import Qz2a5 Qz489 Qz48a Qz2d0 Qz2d6 Qz192 Qz2cf Qz51 Qz2e3 Qz2c2.

Import Qz1ca5 Qz48b.
Import Qz1ca8 Qz1ca7 Qz1ca9.
Import Qz1caa Qz1cae Qz1cac Qz1cab.
Import Qz1caf Qz1cb0 Qz1cad.
Import Qz1c15 Qz13d6 Qz1b10 Qz1c9a.
Import Qz390 Qz119d Qzc77 Qz1cb1.

Import Qzf31 Qzf33.
Import Qz12f8 Qz1bd5 Qz437 Qz22 Qz5ea Qz5eb Qz169f.
Import Qz1bdd Qz464 Qz4ef Qz1b Qz25a Qz1a5 Qz1be0 Qz1bdf.
Import Qz13d1 Qzed6 Qzdff Qz1be4.
Import Qzf30.
Import Qz1be3 Qz1919.
Import Qz1be6 Qz1be9 Qz18fe Qz45e.
Import Qz461.
Import Qz1bea Qz1bd9.
Import Qzeda Qz4f8 Qz2b8 ProtectedGlobal.
Import Qz1bda Qz1bdb Qz4fa Qz484.
Import Qz7f Qz126 Qz707 Qz124 Qz1c5 Qz1c2 Qz251 Qza8.
Import Qz1bde Qz63 Qz4e9 Qzf07 Qz125.
Import Qz3c.
Import Qz82e.
Import Qz410 Qz1bdc Qz1a8.
Import Qz1bd4 Qzf32 Qz1bf5 Qz1bd6 Qz1be5 Qz466.
Import Qz1bf6 Qz1bf7 Qz1bf8 Qz1bf4 Qz1bf1 Qz1bf3 Qz1b14 Qz1bed Qz13cb Qz13e9 Qz13e8 Qz13fd Qz13ff Qzef8.
Import Qz1bff Qz1c03 Qz1c07 Qz1c08 Qz1bbd.
Import Qz5 Qz3 Qz1 Qzb Qzf96 Qz46 Qzdb Qze5 Qz17 Qz11e Qz11f Qz113c Qzedb Qz843 Qz2d4 Qz5f Qzef9 Qz2b2 Qz49 Qz64 Qz1a6 Qz4c Qzd8a.
Import Qz1403 Qz13d2 Qz13cd Qz13cc Qz13be Qz13ce Qz1219 Qz2cb.
Import Qz1197 Qza4 Qz2cd.
Import Qz1404 Qzfbe Qz1412 Qzfbd Qz7e Qz19d Qz2ff Qzd91 Qz4d Qz2e4 Qzda Qz152.
Import Qz1c00 Qz1c01.
Import Qz1c02 Qz1918 Qz12b5.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz81 Qz82 Qze8 Qz2f3 Qz8cd Qz10d5 Qz103b Qz861 Qz93a Qz81a Qze9 Qz860 Qz82a Qz823.
Import Qz139e Qz12f3 Qz12f6 Qz12dd Qzcdb.
Import Qz1b94.

Import Qz1ba0.
Import Qz1d Qzdb Qz9e0 Qz9df Qz9e1 Qz322 Qz2a3 Qz19d Qz1a3 Qz9d3 Qz1c6 Qz2c4 Qzc Qz10 Qzf Qz4ab Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2.
Import Qzf00 Qz1bf Qzed6 Qz2ff Qz45a Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Qzf38 Qzf3a Qzf36 Qzf41 Qzf3f Qzf2b Qzef9.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8.
Import Qzf4d Qz865 Qz869 Qz442 Qz60f.


Import Qz1bab.
Import Qz1bae Qz1baf Qz22 Qz437 Qzca8.
Import Qz1bb0 Qz1702.
Import Qz1bb2 Qz1bb6.
Import Qz1bb7 Qz1bb8 Qz1bbb Qzf95 Qzf9f Qz1bba Qz5f Qz2b0.
Import Qz1bbc Qz1bbf.
Import Qz1bc0 Qz1bc1 Qz1918 Qz45b Qz461 Qz31f.
Import Qz1b9f Qz1bb1 Qz1bc2.
Import Qz464 Qz50e Qzed8 Qzedd Qzedf Qzedb Qz2a5 Qzede ProtectedGlobal Qz2b2.
Import Qz3 Qz5 Qz7e Qze5 Qz46 Qz1 Qzf23 Qz1a4 Qz50b Qz113c Qzf1e Qzd8a Qz17.
Import Qz1919 Qzf25 Qz1bc3 Qz1bc4 Qz1bbe Qz1bbd Qz11aa Qz11a8 Qz1197.
Import Qz1bc5 Qz1015 Qz106 Qze2 Qz1bc6 Qz1bc9 Qzfb8 Qz1b Qz18fe Qz7f Qz2e4 Qz152 Qzd91 Qzda Qz472 Qz126 Qz125 Qz4e9 Qz1401 Qz45e Qzfbe Qz1412 Qzf97 Qz843 Qzfad.
Import Qz100e Qz100d Qz4c1.
Import Qz1c09 Qz14f Qz17e Qz1c0c Qz1bcd Qz1bcb.
Import Qz1bb9 Qz1c0a Qz1c03 Qz45 Qz1a6 Qz1bd0.
Import Qz1be6 Qz1be3 Qz1bf6 Qz1b10 Qz1b17 Qz1b08 Qz1b09 Qz1b0f Qz1b06 Qz1b0a Qz1b03 Qz1b90 Qz1b19 Qz13d6 Qz13a3.
Import Qzd66 Qzd6c Qzd6b Qzdea Qzdf9 Qz9ec Qza4 Qz9f2.
Import Qz1915.
Import Qz1bac Qz67b Qz6b3 Qzf0b Qz1bff Qz1bfe.
Import Qz1c0b.
Import list.
Import Qz1c0d Qz50b Qz1c0e Qz1c0f Qz1c10 Qz1c11.
Import Qzed0 Qz2da Qz1209 Qz13ce Qz461.
Import Qz1bec Qz1911 Qz1b90 Qzf0b Qz1b19 Qz13a3 Qz13d6.
Import Qz1afd Qz1b03 Qz1b00 Qz1b06.
Import Qz1b10 Qz1b17 Qz1b08 Qz1b09 Qz1b0f.
Import Qza Qz19 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import Qz73 Qz32 Qz1f Qz20 Qz23 Qz34 Qz30.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz58.

Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qz4a Qz5f Qza6 Qze4 Qz3e Qz6f.

Import Qz150 Qz2b3 Qz2b0 Qz29a Qz2a7.
Import Qz2b4.
Import Qz3c.
Import Qz967 Qz6d1 Qz965.

Import Qz1af1 Qz40a.
Import Qz3 Qz5 Qz1 Qzdb Qz2ad Qz63 Qz2af Qz963 Qz964 Qz4c Qz4d Qz2a6 Qz7f Qz17 Qz64 Qze5 Qz46.
Import Qz2ae Qz1af2 Qzd90 Qz2b2 Qz72 Qz4ab Qz966 Qz962 Qz4ac ProtectedGlobal Qz2a5 Qz50.
Import Qz1abc Qz1abb Qz1ab4.
Import Qz1af3 Qz1ac6.
Import ffi.
Import Qz2c2 Qz2bb.
Import Qz124.
Import Qz2cc Qz2ca Qz251 Qz2c9.
Import Qz2b5.
Import Qz2cf.
Import Qz2d0.
Import Qz2d1 Qz2d2 Qz2d3 Qz2c0 Qz2c1.
Import Qz2d5 Qz2d8 Qz2d4.
Import Qz2db.
Import Qz2e3 Qz2de.
Import Qz2e5 Qz2ef.
Import Qz2f3.



Import Qz350 Qz34f Qz462 Qz451.
Import Qz93c.
Import Qz952.
Import Qz1abc Qz1abb Qz1abd Qz2af Qz2a6.
Import Qz1af4.
Import Qz1af3 Qz1af5 Qz1aea.
Import Qz1af7 Qz1aff Qz1ada Qz10a8.
Import Qz1afc Qz1ade Qz1adc.
Import Qz72 Qz357.
Import Qz1b04 Qz1af0 Qz1ab6 Qz16e9.

Import Qz95b Qz1b05.
Import Qz14c7.
Import Qz1adb Qz1b07.

Import Qz1b02.
Import Qzdd9 Qzddf.


Import Qz1553 Qz11fa.
Import Qz1b15 Qz11fc Qz1ac6 Qz1aec.
Import Qz151.
Import Qz1af6 Qz1afd.

Import Qz1a51 Qz1957.


Import Qzeed Qz1425.
Import Qz1b1b Qz2d9 Qz2ed Qzd8b.
Import Qz1793.
Import Qz1b30 Qz1b2f.
Import Qz1b0e.
Import Qz15ba.
Import Qz160 Qz170 Qz107.
Import Qz15d Qz15f Qz15b Qz93.
Import Qz15e Qza5 Qz17b Qz17c Qz17f.

Import Qz181 Qz17d.
Import Qz157.
Import Qz182.
Import Qz184 Qz185.
Import Qz186.
Import Qz517.
Import Qz518 Qz16f Qz17e Qz154.

Import Qz526 Qz5c8 Qz5c7.
Import Qz15c Qz1ab2 Qz16e7.
Import Qz1ab3 Qz16e6 Qz580 Qz39b.
Import Qz1cb4 Qz1cb1 Qz1ab4.
Import Qz520 Qz51e Qz16e Qz163 Qz524 Qz523 Qz16d.
Import Qz525 Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz9fb Qz9f9.
Import Qz9fe Qzdee Qz599 Qze04.
Import Qzd7b Qz543 Qz564 Qz538 Qze05 Qze06 Qze07 Qz9f8 Qze09 Qz544 Qz328 Qzdeb Qze0f Qz53e.
Import Qze10 Qze17 Qze14 Qze0a.
Import Qze18 Qz52c.
Import Qze19 Qze1a Qze15.
Import Qz562.
Import Qze20 Qze3d Qze39 Qze3c Qz679.
Import Qze44 Qz5c5 Qze1f.
Import Qz98d Qze49.
Import Qze4c.
Import Qze50 Qze4d.
Import Qz657 Qz356.
Import Qz1caf Qz1cb0.
Import Qz4eb Qz4f0 Qz4ed Qza4.
Import Qzf04.
Import Qzf2c Qzf2d Qzf2f Qz4c5 Qz4c4.
Import Qzf30 Qz13fc.
Import Qz13cb Qz13cc Qz1403 Qz13d2 Qzf2e.
Import Qz1bb5 Qz1b9c Qz1bd5 Qz169f Qz978.

Import Qz1c55 Qz1be2.
Import Qz1b9f Qz1bed Qz1b14 Qz1bd9 Qz2da Qz1209 Qz45e.
Import Qz1be6 Qz13a3 Qz1be3.
Import Qz16a0 Qz12f8 Qz891 Qzd2f.
Import Qz13fd Qz13e9 Qz13fb Qzdff Qzed6 Qzed7 Qz13e8 Qz1917 Qzede.
Import Qz191a.
Import Qz1bf6 Qz1b17 Qz1b08 Qz1b0f Qz1b06 Qz1b0a.
Import Qz19b7 Qz18bb Qz1bf9 Qz1a1e.
Import Qz1cd4.
Import Qz1c5e.

Import Qz468.
Import Qz4ad Qz4ae.
Import Qz4bd.
Import Qz9d5 Qz9c1 Qzeac Qzd8f Qz6c1 Qz865 Qz869.
Import Qz6d0 Qz4b9.
Import Qz71 Qz968 Qz965 Qz13ae Qz13af Qz13b0 Qz2cb.
Import Qz6db Qz6da Qz444.

Import Qzec9 Qz947 Qz352 Qz322 Qz34e.
Import Qz13be Qz703.
Import Qz121a Qz1965 Qz1b1c Qz1219 Qz62f Qz13b3 Qz4ac Qz13c1 Qz390 Qz46a Qz469 Qzedb Qzeab.
Import Qzd8c Qzed0 Qz2f1 Qz490.
Import Qz1b24 Qz467 Qz466.
Import Qz13b2 Qz1b25 Qz1b1d Qz1cd6 Qz1b8f Qz1b09 Qz1b00 Qz1c46 Qz1b12 Qz1b03 Qz73e Qz38f Qz6d1 Qz1b2a Qz13b1.
Import Qz1b33 Qz2ee Qz1b1a.
Import Qz1b10 Qz1b19 Qz13ce Qz463.
Import Qz1100 Qz13d3 Qz1b66.
Import Qz1c99 Qz1b90 Qz1c41.
Import Qzcf3.
Import Qzdfc Qze90 Qz9ff Qza15 Qzb33 Qzb34 Qzb1e.
Import Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5.
Import Qz4b8 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4 Qz99a Qz99c.
Import Qz9b3 Qz1a2 Qz7 Qz516.
Import Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be.
Import Qz316 Qz2ff Qz43a Qz9cc Qz6b1 Qz655.
Import Qz431 Qz973 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e5.
Import Qz9e4 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b.
Import Qza14 Qza02 Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52.
Import Qzb90 Qzb8f Qz7fa Qzbd1 Qzbd4 Qz31c Qzc6d Qzc76 Qzc77 Qzc78 Qzca2.
Import Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa Qzcab Qzcce Qzccf Qzc9a.
Import Qzc86 Qzc83 Qz2c8 Qz511 Qzcd0 Qz1c7 Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d.
Import Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzcda Qzd5f.
Import Qzd54 Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qz66d.
Import Qzd65 Qzd6a Qzd75 Qzde6 Qz43d Qz31a Qz319.
Import Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18 Qzde7 Qze64 Qzdfa Qzcfa Qze91 Qze92.
Import Qzde8 Qzdfe Qzcf9 Qzce2 Qze66 Qzdf9 Qzd77 Qzea8 Qzea9.
Import Qzeb6 Qz4c6 Qzeb8 Qz6de Qz115c Qz115d Qzeff Qz114d Qzf19.
Import Qz115e Qzf16 Qz1161 Qz1157.
Import Qz116c Qz116e Qz118e Qz1190 Qz1191.
Import Qz4f3 Qz4f8 Qzda Qz152 Qz2cd Qz94b Qz508 Qz3fb.
Import Qz180 Qz1b Qz95d Qz253 Qz25a.
Import Qz96d Qzdf1 Qz259 Qz52 Qz507 Qz2b0 Qz249 Qz4d0 Qz321 Qzdf2.
Import Qzdf3 Qzdf4 Qzd97 Qzd96 Qzd91 Qz153 Qz2b4 Qz4b7 Qz2b2 Qz2f0.
Import Qzdf5 Qzdf0 Qz4aa Qzdf7 Qzdc7 Qzdbf Qz2a5 Qzef7.
Import Qzeba Qzdf8 Qzf4f Qzf50 Qzdc8 Qzf52 Qz9fa Qzf5f.
Import Qzf5e Qzf62 Qz2b9 Qzf63 Qzd8e Qzf61 Qzf60 Qzf66.
Import Qzf68 Qzf65 Qzf6a Qz971.

Import Qzf91 Qzf92.
Import Qz903 Qz11a7 Qz11b3 Qz11b8 Qz11bd.


Import Qz11bf.

Import Qzf6c Qz31f Qz461.
Import Qz2b7 Qzf71 Qz970 Qzf6e Qzf6d Qz2b8 Qz2bf.
Import Qzf6b Qzf72 Qz464.
Import Qzf86.

Import Qzf8d Qzf88.
Import Qzed4 Qzf8f Qz159.
Import Qzf90 Qzf8e.
Import Qzf87 Qzf89 Qzf93.
Import Qz11c1.
Import Qz109f Qz11d1 Qz11c0.

Import Qz1cdb Qz11d2.

Import Qz13bb.
Import Qz2a3 Qz1c2 Qz1c5.
Import Qzf41 Qzf Qz1c6 Qz1cdc Qzf42.
Import Qz1d44.
Import Qz1ca0 Qz1d45 Qz19d Qz1a3.
Import Qz1d46 Qz1d49 Qz94e Qzf70 Qz473.
Import Qz1d4a Qz1d4b Qz1d42 Qzf54.
Import Qz1d4c Qz1d50.
Import Qz1d53 Qzf94 Qz11be Qz1d39.
Import Qz1d58.
Import Qz1ad2 Qz1d59 Qz437 Qz2ce.
Import Qz1b68 Qz1d5a.
Import Qz1d5b.

Import Qz1d5c.
Import Qz1d5d Qz45a Qz2c4 Qz457.
Import Qz1d69.

Import Qz1cd3 Qz1cd5.
Import Qz1 Qz49 Qz63 Qze4 Qz196 Qzd7 Qza8 Qz131 Qz90.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import Qz258 Qz172.
Import Qz2a7 Qz2a8.


Import Qz1ad.
Import Qz2f6 Qz2f7 Qz2f8.
Import Qz2df.
Import Qz6b5 Qzdb Qze58 Qz1159 Qz1158 Qz50 Qzefa Qz6af Qz162 Qzd66 Qz889 Qze1d.
Import Qz1cb3 Qz1aa9 Qz1cb2 Qz2f9 Qzc2c.
Import Qzf24.
Import Qz126 Qz125 Qz4e9.

Import Qz22 Qz1d Qz1919 Qz1203 Qz1c1 Qz1ccf Qz2e4.
Import Qz64 Qz436 Qz60f Qz5f2 Qz5f.
Import Qz11f7.
Import Qz254 Qz24e Qz24b Qz24d Qz24a Qz248 Qz3 Qz191 Qzc Qz10 Qz11 Qz17 Qzce Qz7d Qzd6 Qzfd.
Import Qz5 Qz255 Qz7e Qz19b Qz1c8.

Import Qz1ca5 Qz1ca6 Qz1ca7 Qz1ca9 Qz1cab Qz1cac Qz1c13.
Import Qz1cd1 Qz1cd0 Qz1cad.
Import Qzf43 Qz11aa Qz11a8 Qzedc.
Import Qz11ab Qz11ad.
Import Qz11af Qz4b.
Import Qz11b0.
Import Qz1ace Qzf25 Qz9d3 Qzf38 Qzf36.
Import Qz1acf Qz1207 Qz1205 Qz1206 Qzf3a Qzf3f.
Import Qz1ad0.
Import Qz13d6.
Import Qze51 Qzf76 Qz1aa7.
Import Qze1e Qze48 Qzf73 Qze55 Qz6b0 Qz161 Qz9fd Qzd68 Qz4ab Qzd8a.
Import Qza12 Qz183 Qz7f.
Import Qzf74 Qzf0f.
Import Qzf83 Qzf84 Qzf75.
Import Qzf85 Qz113c Qz1197.
Import Qz116d Qz1170.
Import Qz9ec Qz11b4 Qz11ba.
Import Qzded.

Import Qzf81 Qz11bb.
Import Qz1d6a Qz1cd2.
Import Qzf69 Qzf6f Qzf23 Qz11f8 Qz94d Qz1a5 Qz1a70 Qzefc Qzf0a Qz684 Qz93e Qz944 Qz484 Qz482 Qze7e Qz4fa Qz1be Qz1c15 Qz11da Qzef9.
Import Qzf17 Qz115f.

Import Qz1154.
Import Qz1153 Qz1160.
Import Qzd63 Qzdfd Qzd6b.
Import Qz1171 Qz1155 Qz1186.

Import Qz118a Qz1189.
Import Qz1188 Qz118f Qz1196 Qz186f Qz1cb5 Qz946.
Import Qz993 Qze93.
Import Qzde9 Qz1187.
Import Qz9ed Qz5eb Qz5ea Qz9e6 Qz99b Qz46b Qz9e2 Qz46c Qz2a0.
Import Qz1701 Qz160c Qz160d Qz160b Qz1702 Qz1bf Qzca7 Qzca8.
Import Qzced.
Import Qz1d6c Qz1d73 Qz1d74 Qz1d75.
Import Qz1d6b Qz1156 Qz18a Qz11bc.
Import Qz6b3 Qz1bfd Qzf0b.
Import Qz1bac Qz67b.
Import Qz1bfe.
Import Qz1a4 Qz1015 Qz1918 Qz8c Qz45b Qz45f Qz51.
Import Qz1c00 Qz1c04 Qz1c05.
Import Qz1bc9 Qz1c06 Qz1bc6 Qz1016.
Import Qz1bf8 Qz1bbf Qz1bbe Qz1bc4 Qz1bef Qz1406 Qz1407 Qz1409 Qzf96 Qzf97 Qz1bd0 Qz1a6 Qz45.
Import Qz1bb9 Qz1c0a Qz1c03.
Import Qzd82 Qzefd Qzc30 Qzd64.
Import Qz115a Qz115b.
Import Qzd6c Qz11d3 Qz1192 Qz11a3 Qz843.
Import Qz11d4 Qze9d.
Import Qz11f5 Qzf1e Qzdea Qze5f.

Import Qz1d76 Qz1c9a Qz1c12 Qz1c09 Qz1c0b Qz11f6.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* A write confined to [scratchStart, rec) keeps rj_inv. *)
Theorem rj_window_write {F}(s t o:state 64 F) root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->rj_inv o ev rec tail l bs tx msg fence first s ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
rj_inv o ev rec tail l bs tx msg fence first t.
Proof.
intros N(Lx & Cx & Ox)Gl D B Low High.
pose proof Cx as(owns & Rt & Res).
pose proof Rt as(hp & old & fresh & warm & Hp & Al & Lim & BsF & TxF & Fe0 & Mg & Fi & Bs & Ts & Bl & Tx & Wa & Gr & Un & Bd).
change(w2n heap_limit)with scratchStart in Lim.
assert(Track:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ intros b len a Ob(Cw1 & Cw2);apply Low;destruct(Bd b len Ob)as(_ & _ & E);lia. }
pose proof Lx as(Sx & Px & _).
pose proof Px as(Act & Tl & _).
destruct(nested_frame_geometry _ _ _ N)as((Fe & Gap & _) & _).
assert(Frames:forall p r0,List.In(p,r0)((ev,rec)::tail) ->frame_record p /\w2n rec<=w2n r0 /\pair_packet s p r0).
{ intros p r0[E|I].
- injection E as <- <-;exact(conj Fe(conj(N.le_refl _)(full_pair s ev rec Act))).
- destruct(nested_records_above _ _ _ _ _ N p r0 I)as(Hr & Fp);split;[exact Fp|split;[lia|exact(full_pair s p r0(Tl p r0 I))]]. }
assert(Hdr:forall p r0,List.In(p,r0)((ev,rec)::tail) ->forall tab,gas_cell s p 136=panSem.Word tab ->
w2n rec<=w2n tab /\w2n tab+88<=w2n p).
{ intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp & Sr & (tab' & keys & nodes & ord & cap & size & stride & P136 & D1 & Order & W1 & Rb & L1)).
rewrite Tb in P136;injection P136 as <-;pose proof Order as(O1 & O2 & O3 & O4 & O5);lia. }
destruct(packet_hp s ev rec tail Px)as(hp0 & Hp0).
assert(E0:hp0=hp)by(unfold heap_ptr_at in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as ->;reflexivity).
subst hp0.
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals t)k0=FLOOKUP(globals s)k0)by(intros k0 _;now rewrite Gl).
split.
- apply(xinv_high_update s t root stack ev rec tail l rec N D Gk);[|exact(N.le_refl _)|exact High| | |exact Lx].
+ intros low(h1 & H1 & L1);exists h1;split;[unfold heap_ptr_at in *;now rewrite Gl|lia].
+ intros a A;destruct(active_cell_shape_hp s ev rec hp a(full_pair s ev rec Act)Fe Hp A)as[Below|[Mid|[E|E]]].
* apply Low;lia.
* apply High;lia.
* subst a;apply High;pose proof Fe as(Lo' & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* subst a;apply High;pose proof Fe as(Lo' & Ro & _);change scratchEnd with 2965299200 in Ro;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intros p r0 b len I Rs a Cw;destruct(Res p r0(or_intror I)b len Rs)as(Ob & _);exact(Track b len a Ob Cw).
- split.
+ apply(chain_keep s t root stack ev rec tail bs tx msg fence first N Px Gl D B Low);[|exact Cx].
intros p r0 I tab Tb;destruct(Frames p r0 I)as(Fp & Sr & _);destruct(Hdr p r0 I tab Tb)as(Ht & Hp2).
pose proof Fp as(Lp & Rp & _);change scratchEnd with 2965299200 in Rp.
split;[apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply High;rewrite frame_slot_offset by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+ intros a A;rewrite<-(Ox a A);apply High.
destruct A as([(off & Off & ->)|Hh] & _);[rewrite frame_slot_offset by(pose proof Fe as(_ & Ro & _);change scratchEnd with 2965299200 in Ro;change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.
End Qz1d83.

Module Qz1d84.
Import asm.
Import Qz2a0.
Import Qz4b.
Import Qz60f Qz46.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz5 Qz3 Qz7e Qz1.
Open Scope N_scope.

Import Parameters.
Import Qz51 Qz17.
Import Qz1a3 Qz1d.
Import SourceSemantics.
Import Qz1cce Qz1cd1 Qz1cb5 Qz1d6a Qz13a3 Qz1c9a Qz1cad Qz45b Qze5 Qzf23 Qz11f8 Qzf1e Qz11d3 Qz1192 Qzdfe Qz436 Qz9ff Qz22 Qz2ff Qzdb Qzd8a Qz11da.
Local Opaque evaluate guestAst guest_table.

Import Qz1d6c Qz441 Qz43c Qz2f4 Qz62f Qz5f Qzf85 Qz1cd7 Qz11bc Qzf6c Qz18a Qz684 Qz50 Qz162.
Import extra.
Import Qzf69 Qz94d Qz1a6 Qzed7 Qz1b92 Qz1c15 Qz1a5 Qz1be5 Qz1a2 Qz4fa Qz4e9 Qz464 Qz11d3.

Import Qz1d71 Qz1d72 Qz1cce Qze7e Qz45f Qz93e Qzdff Qzed6 Qz437 Qz115a Qz946 Qz1cb5 Qzdea.

Import Qz1d78 Qz1d79 Qz944 Qz11a8 Qz113c.
Import Qz1d81 Qz1d82 Qz1d77 Qzf95 Qz1197.
Import Qz843 Qz1c12 Qz1c0d Qz1d83 Qz31f Qz461 Qz11f6 Qze5f Qz1918.
Definition copy_span {F}(x:state 64 F)ev args:=
forall vs o sz,extra.OPT_MMAP(eval x)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(load_table(memory x)ev 24)<=w2n o /\w2n o+w2n sz<=w2n(load_table(memory x)ev 24)+w2n(load_table(memory x)ev 32).

Import Qz1d70 Qz1d7f Qz1d80.
Lemma copy_buffer_reads {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:
panSem.code x=guest_table ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->copy_span x ev args ->
Qz7e.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\placed_frame_buffer z ev /\meter_cells x z ev.
Proof.
intros Cy (N & J & LF & LH) Buf Span En Body Flow.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_entry_frame x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz & Bz).
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct(Buf)as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 J)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|intros i I;apply High].
pose proof Fr as(_ & TopBound & _);change(w2n ev+280<=2965299200)in TopBound.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact N|split;[exact(rj_window_write x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(lookup_handles_heap_words x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.

Definition copy_guard:=match copy_after_code with panLang.Seq p _=>p|_=>panLang.Skip end.
Definition copy_pc:=match copy_after_code with panLang.Seq _ p=>p|_=>panLang.Skip end.

Lemma copy_tail_reads {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r:
mapped x ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->
bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z /\placed_frame_buffer z ev /\(metered_stack h x ev rec ->metered_stack h z ev rec).
Proof.
intros M B Buf Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>bal_inv h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u /\placed_frame_buffer u ev /\(metered_stack h x ev rec ->metered_stack h u ev rec)).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H (I & Fp & G);exact(conj(bal_inv_data h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(buffer_data_transfer s t ev E Fp)(fun A=>metered_data h s t ev rec E (G A)))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I & Fp & K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(copy_buffer_reads u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o
(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By & Fy & Cells).
exact(conj By(conj Fy(fun A=>metered_fields h u y ev rec (K A) (proj1(proj1(proj1(proj2 By)))) Cells))). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf(fun A=>A)))E Lf)as(I & Bz & K);exact(conj I(conj Bz K)).
- destruct(Guard _ _ (reached_root _ _)(conj B(conj Buf(fun A=>A)))E Logic.I)as(I & By & K).
split.
+ exact(balance_phrase h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r
ltac:(vm_compute;reflexivity)(path_mapped _ _ _ _ M S)I R Lf).
+ split.
{ destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & _ & _) & _).
exact(proj2(buffered_phrase copy_pc y z ev rec 3 r ltac:(vm_compute;reflexivity)
(path_mapped _ _ _ _ M S) Fr (conj(proj1(proj1(proj2(proj2 I))))By) R Lf)). }
intro A;destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
exact(metered_chain h y z ev rec (K A)(metered_phrase copy_pc y z ev rec 3 r ltac:(vm_compute;reflexivity)
(path_mapped _ _ _ _ M S) Fr Gap (proj1(K A)) R Lf)).
Qed.
End Qz1d84.

Module Qz1d85.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzbff Qz13d8 Qz1451 Qz320 Qz2f4 Qz165a Qz191 Qz7e Qz19d Qz46b Qz31f Qz1a2 Qz50 Qz3 Qz5 Qz1 Qz196 Qzb38 Qz154a Qz3e Qz431 Qz4bf.

Local Opaque evaluate guest_table.
Definition cache_reader_body:=function_body guestFn_ws_get_storage.
Definition cache_entry_mark (p:prog 64):bool:=
match p with
| Dec tab One (panLang.Load One(Op Add[Var Global ws;Const off]))(DecCall result(Comb[One;One])f _ _)=>
bool_decide(tab=strlit "t" /\ws=strlit "ws" /\off=n2w 32 /\result=strlit "m" /\f=strlit "htab_get")
|_=>false end.
Definition calls_storage_cache f:=bool_decide(f=strlit "ws_storage_trie").
Definition scoped_storage_cache_call (p:prog 64):bool:=
match p with Call _ f _|DecCall _ _ f _ _=>calls_storage_cache f|_=>false end.
Definition storage_cache_use:prog 64:=
match cache_reader_body with DecCall _ _ _ _ (DecCall _ _ _ _ (Seq _ q))=>q|_=>Skip end.
Definition storage_root_tail_read:prog 64:=
match cache_reader_body with DecCall _ _ _ _ q=>q|_=>Skip end.

Definition storage_cache_gate:prog 64:=
match storage_root_tail_read with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition storage_cache_guard:prog 64:=
match storage_cache_gate with Seq g _=>g|_=>Skip end.
Definition cache_gate_mark (p:prog 64):bool:=
match p with Seq _ q=>scoped_storage_cache_call q|_=>false end.
Local Example storage_cache_gate_shape:storage_cache_gate=Seq storage_cache_guard storage_cache_use.
Proof. reflexivity. Qed.
Local Example root_reader_shape:cache_reader_body=
DecCall(strlit "root")One(strlit "ws_storage_root_of")[Var Local(strlit "addr")]storage_root_tail_read.
Proof. reflexivity. Qed.
Local Example incoming_witness_cache:
forallb(declaration_origin cache_entry_mark calls_storage_cache)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent cache_entry_mark(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(disallowed_parent cache_entry_mark(fun _=>false))(fun _=>true)cache_reader_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_cache_call_sites:
guest_sites scoped_storage_cache_call cache_reader_body=[storage_cache_use;storage_cache_use].
Proof. vm_compute;reflexivity. Qed.
Definition storage_read_prefix_helper f:=existsb(fun k=>bool_decide(f=k))storage_reader_names&&
negb(bool_decide(f=strlit "ws_get_storage")).
Local Example storage_cache_root_prefix:
forallb(excluded_entry scoped_storage_cache_call storage_read_prefix_helper)(functions guestAst)=true /\
forallb(excluded_entry cache_gate_mark storage_read_prefix_helper)(functions guestAst)=true /\
excludes_before_gate cache_gate_mark scoped_storage_cache_call storage_read_prefix_helper cache_reader_body=true /\
checked_marked_prefix cache_gate_mark storage_read_prefix_helper cache_reader_body=true /\
excludes_site scoped_storage_cache_call storage_read_prefix_helper storage_cache_guard=true /\
Qz3e.framed(strlit "root")storage_cache_guard=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example storage_cache_gate_sites:
guest_sites cache_gate_mark cache_reader_body=[storage_cache_gate;storage_cache_gate].
Proof. vm_compute;reflexivity. Qed.

Local Lemma use_has_no_nested_cache {F}(s t:state 64 F):
forallb(excluded_entry scoped_storage_cache_call storage_read_prefix_helper)(functions guestAst)=true ->
code s=guest_table ->reached storage_cache_use s storage_cache_use t ->t=s.
Proof.
intros Closed C At.
destruct(reach_first _ _ _ _ At)as[(_ & <-)|(body & en & Step & Rest)];[reflexivity|].
exfalso.
pose proof(child_code _ _ _ _ C Step)as Ce.
assert(Safe:excludes_site scoped_storage_cache_call storage_read_prefix_helper body=true).
{ unfold storage_cache_use,cache_reader_body in Step.
cbn[function_body guestFn_ws_get_storage panLang.body]in Step.
inversion Step;subst;[|reflexivity].
eapply excluded_body;[exact Closed|exact C|eassumption|reflexivity]. }
pose proof(excluded_reach _ _ Closed _ _ _ _ Ce Safe Rest)as No.
change(true=false)in No;discriminate.
Qed.
Local Transparent guest_table.
Local Example root_reader_lookup:FLOOKUP guest_table(strlit "ws_storage_root_of")=
Some([(strlit "addr",One)],(storage_root_body,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque guest_table.

Local Lemma binding_path_step {F} mark target (u s:state 64 F) k sh f args tail:
mark(DecCall k sh f args tail)=false ->
caller_path mark target u (DecCall k sh f args tail)s ->
exists p ls rt rv done,
entry_call s f args p ls rt /\
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),done) /\
shape_of rv=sh /\caller_path mark target u tail(set_var k rv(set_locals(locals s)done)).
Proof.
intros Off Path;inversion Path;subst;[congruence|].
do 5 eexists;split;[eassumption|split;[eassumption|split;[first [eassumption|reflexivity]|eassumption]]].
Qed.

Local Lemma exact_cache_binding(root:word 64):
lookup_code guest_table(strlit "ws_storage_trie")[ValWord root]=
Some(cache_body,(FEMPTY |+ (strlit "root",ValWord root),One)).
Proof.
unfold lookup_code;rewrite cache_decl.
match goal with |- (if ?test then _ else _)=_ =>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end.
Qed.

Theorem returned_root_at_storage_cache {F}(s cache:state 64 F):
code s=guest_table ->
reached cache_reader_body s cache_body cache ->
exists (entry done:state 64 F)root,
state_frame entry=state_frame s /\
evaluate(storage_root_body,entry)=(Some(panSem.Return(ValWord root)),done) /\
has_word cache(strlit "root")root.
Proof.
intros C E;destruct incoming_witness_cache as(D & Parents & Root).
destruct(reached_incoming cache_entry_mark (fun _=>false) calls_storage_cache D Parents cache_reader_body s cache cache_body
C Root eq_refl E eq_refl)
as(site & caller & Site & _ & [Bad|(fn & args & ls & rt & Name & Here & (vals & Args & Lookup & _) & ->)]);[discriminate|].
assert(Mark:scoped_storage_cache_call site=true)
by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];exact Name).
pose proof(reached_selected _ _ _ _ _ C Site Mark)as Member.
rewrite storage_cache_call_sites in Member.
assert(SiteEq:site=storage_cache_use)by(destruct Member as[<-|[<-|[]]];reflexivity).
subst site.
destruct storage_cache_root_prefix as(Closed & Gates & Before & Prefix & Guard & Slots).
destruct(reaches_through_gate cache_gate_mark scoped_storage_cache_call storage_read_prefix_helper
Closed cache_reader_body s storage_cache_use caller C Before Site Mark)
as(gate & midpoint & Marked & At & GatePath).
pose proof(reached_selected _ _ _ _ _ C At Marked)as InGate.
rewrite storage_cache_gate_sites in InGate.
assert(G:gate=storage_cache_gate)by(destruct InGate as[<-|[<-|[]]];reflexivity).
subst gate.
pose proof(checked_mark_is_caller_prefix _ _ Gates _ s _ midpoint Prefix C At Marked)as Path.
rewrite root_reader_shape in Path.
destruct(binding_path_step _ _ _ _ _ _ _ _ _ eq_refl Path)
as(body & root_locals & rshape & val & done & (avs & _ & L & _) & Run & Typed & Tail).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C root_reader_lookup L)as ->.
destruct(shaped_one val Typed)as(root & ->).
pose proof(spine_slot_sound _ _ _ _ _ (strlit "root") Tail eq_refl)as Saved.
assert(Keep:has_word midpoint(strlit "root")root)
by(unfold has_word;rewrite Saved;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MidCode:code midpoint=guest_table)by exact(path_code _ _ C _ _ At).
rewrite storage_cache_gate_shape in GatePath.
destruct(reach_first _ _ _ _ GatePath)as[(Eq & _)|(q & en & Step & Rest)];[discriminate Eq|].
pose proof(child_code _ _ _ _ MidCode Step)as EnCode.
inversion Step;subst.
- pose proof(excluded_reach _ _ Closed _ _ _ _ MidCode Guard Rest)as No.
change(true=false)in No;discriminate.
- pose proof(use_has_no_nested_cache _ _ Closed EnCode Rest)as Same;subst en.
lazymatch goal with E:evaluate(storage_cache_guard,midpoint)=(None,caller) |- _=>
pose proof(framed_sound (strlit "root") storage_cache_guard Slots midpoint caller None E Logic.I)as Fin end.
assert(Arg:has_word caller(strlit "root")root)by(unfold has_word;now rewrite Fin).
change(strlit "ws_storage_trie"=fn /\[Var Local(strlit "root")]=args)in Here.
destruct Here as[<- <-].
cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as <-.
rewrite(path_code _ _ C _ _ Site),exact_cache_binding in Lookup.
pose proof(f_equal(fun x=>
match x with Some(_,(fields,_))=>FLOOKUP fields(strlit "root")|None=>None end) Lookup)as Key.
change(Some(ValWord root)=FLOOKUP ls(strlit "root"))in Key.
exists(set_locals root_locals(dec_clock s)),done,root.
exact(conj eq_refl(conj Run(eq_sym Key))).
Qed.
End Qz1d85.

Module Qz1d86.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz72 Qz3 Qz1 Qz119d Qz356 Qz17 Qz63 Qz119b Qz5 Qz49 Qz8c Qz199.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Lemma node_scratch_return {F}(s t:state 64 F)sp v:
mapped s ->scratch_value sp(globals s) ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
scratch_value sp(globals t).
Proof.
intros M Ptr E.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite (proj1 M) in L.
destruct (mark_result pc ls rt s z sp mark L Ptr Call) as [-> ->].
destruct (returned_decl _ _ _ _ _ _ _ Rest) as (e & y & _ & Body & ->).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert (NoR:forall (a b:state 64 F) w,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros a b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word (set_var (strlit "nd") item (set_locals (locals start) parsed)) (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (extra.OPT_MMAP (eval (set_var (strlit "nd") item (set_locals (locals start) parsed))) [Var Local (strlit "mark")]=Some args') in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 (mapped_preserved _ _ _ _ Run M)) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
apply return_local_state in Finish;subst endst.

change(FLOOKUP(globals done0)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.

Definition storage_seed f:=bool_decide(f=strlit "_decode_witness_node") || ext_scratch_seed f || scratch_rlp f.
Lemma storage_seed_env {F} sp:@credit_env(scratch_value sp) F storage_seed.
Proof.
intros f Q;unfold storage_seed in Q;apply orb_true_iff in Q as[Q|Q];[|exact(scratch_rlp_env sp f Q)].
apply orb_true_iff in Q as[Q|Q];[|exact(ext_scratch_seed_env sp f Q)].
apply bool_decide_spec in Q;subst f;intros vs pc ls sh L s t v M S E.
assert(Fn:FLOOKUP guest_table(strlit "_decode_witness_node")=Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(node_scratch_return (set_locals ls s)t sp v M S E).
Qed.

Definition storage_helpers:=List.map strlit ["ws_get_account_optional";"ws_storage_root_of";"decode_witness_to_mpt";"ws_storage_trie";"bswap64";"u256_from_be";"ws_get_storage";"stor_lookup"].
Definition storage_calls:=Eval vm_compute in fold_left add_arena_routine storage_helpers storage_seed.
Example storage_check:arena_check storage_calls(function_body guestFn_get_storage)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem storage_returns_scratch {F}(s t:state 64 F)sp v:
mapped s ->scratch_value sp(globals s) ->evaluate(function_body guestFn_get_storage,s)=(Some(panSem.Return v),t) ->scratch_value sp(globals t).
Proof.
intros M Sp Run.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) storage_helpers storage_seed (storage_seed_env sp))as Env.
exact(credit_check_sound _ (scratch_unrelated sp) _ Env _ storage_check s t _ M Sp Run Logic.I).
Qed.
End Qz1d86.

Module Qz1d87.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qzd6b Qz464 Qz1cc2 Qz6b5 Qzdb Qz3 Qz16f3 Qz1 Qzfb8 Qz16f6 Qz1a9d Qz16f1 Qz1710 Qz46 Qz1688 Qz17 Qzdfe Qz2ff Qz1686 Qz1242 Qz31f Qz7e Qz51 Qzd78 Qze51 Qzefd Qz1684 Qzdea Qzd6c Qz5 Qz67b Qz9fd Qzf76 Qz13ac Qz100d Qz9ec Qz6b7 Qz6b0 Qz162 Qzca Qzd66 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import extra.
Import ListNotations.

Definition read_mark_state {F}(s:state 64 F):=
exists hp bs q,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\
gas_cell s bs 72=Word(table_address q) /\table_stride q=24 /\reusable_instance_ready s hp q.

Lemma read_mark_after_tx_set {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s tx 24=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
read_mark_state t.
Proof.
intros(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds)
Slot M T K V Run.
destruct(row_binding_member _ _ _ _ account_index_table Bl ltac:(apply in_or_app;right;now left))
as(xs & q & ys & Eq & (_ & Field) & _ & Str).
destruct(row_binding_member _ _ _ _ (Build_record_table 24 52 56 32) Tx ltac:(right;right;now left))
as(us & r & vs & Er & (_ & Cell) & _).
change(gas_cell s tx 24=Word(table_address r))in Cell;rewrite Cell in Slot;injection Slot as <-.
change(gas_cell s bs 72=Word(table_address q))in Field.
assert(Iq:List.In q old)by(rewrite Eq;apply in_elt).
assert(Ir:List.In r fresh)by(rewrite Er;apply in_elt).
assert(Ne:table_address r<>table_address q).
{ intros E;rewrite Er,!map_app in ND;cbn[map]in ND.
rewrite <-!app_assoc in ND.
rewrite app_assoc in ND.
apply(List.NoDup_remove_2 _ _ _ ND).
rewrite E;apply in_or_app;left;apply in_or_app;left;apply in_map;exact Iq. }
assert(Q:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(R:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now right).
destruct(Items r R)as(Ready & Apart).
destruct(Items q Q)as((Low & Width & Wide & Rep) & _).
destruct(setter_layout_globals s t hp ret M H Al Lim Run)as(Keys & stop & P & _ & Grow & Cap).
exists stop,bs,q;split;[exact P|split;[exact Cap|]].
split;[rewrite (Keys _ (or_introl eq_refl : List.In(strlit "bs")setter_layout_keys));exact Bs|].
pose proof(reusable_set_segment s t hp r key value ret Ready H Lim M T K V Run)as Keep.
split.
- assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first bs 80)
by(left;left;left;auto).
destruct(Bounds _ _ Own)as(A & B & C).
unfold gas_cell in *;rewrite(Keep bs 80 _ A B C (proj1(apart_as_segments _ _)Apart bs 80 Own));[exact Field|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Str|split;[exact Low|split;[exact Width|split;[exact Wide|]]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(reusable_contents_frame s t hp stop _ _ _ 3 _ Rep Grow Width Str D B _).
intros base len cell Seg C.
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Low Wide base len Seg)as(L & Len & Top).
exact(Keep base len cell L Len Top(proj1(apart_as_segments _ _)(Pairs r q R Q Ne)base len Seg)C).
Qed.

Local Example mark_shapes:sget(Qz1242.params(strlit "htab_set"))(strlit "key")=Some One /\
sget(Qz1242.params(strlit "htab_set"))(strlit "value")=Some One.
Proof. vm_compute;split;reflexivity. Qed.

Lemma read_mark_transfer {F}(s t:state 64 F):
read_mark_state s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->read_mark_state t.
Proof.
intros(hp & bs & q & H & L & B & G & Str & Low & Width & Wide & Rep) Mem Gl D End.
exists hp,bs,q;unfold heap_ptr_at,gas_cell in *;rewrite Mem,Gl.
split;[exact H|split;[exact L|split;[exact B|split;[exact G|split;[exact Str|]]]]].
split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(reusable_contents_frame s t hp hp _ _ _ 3 _ Rep (N.le_refl _) Width Str D End _).
intros;now rewrite Mem.
Qed.

Lemma tx_mark_peer {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped x ->runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
evaluate(gs_head_set,x)=(None,z) ->read_mark_state z.
Proof.
intros M R Run.
pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(call_none _ _ x z Run)as(b & ls & rt & v & y & En & Body & ->).
destruct(hrow_entry x _ (strlit "ts") tx 24 _ b ls rt(proj1 M)(or_introl eq_refl)Ts En)as(tab & T & Slot).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1710.hset_lookup)as ->.
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
destruct(So _ _ (proj1 mark_shapes))as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ (proj2 mark_shapes))as([[value]| |] & V & Shv);try discriminate Shv.
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
refine(read_mark_transfer y (set_locals(locals x)y) (read_mark_after_tx_set (set_locals ls(dec_clock x)) y bs pl rows n bo arr tx log builder msg fence first tab key value v
R' Slot M T K V Body) eq_refl eq_refl eq_refl eq_refl).
Qed.

Lemma pre_state_mark_high {F}(x z:state 64 F) v:
mapped x ->read_mark_state x ->
evaluate(function_body guestFn_record_pre_state_read,x)=(Some(panSem.Return v),z) ->
forall a,scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros M (hp & bs & q & H & L & Bs & Cell & Str & Ready) Run.
cbn[function_body guestFn_record_pre_state_read body]in Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Mark & End).
rewrite(proj1(ret_const _ _ _ _ End)).
destruct(call_none _ _ x mid Mark)as(b & ls & rt & rv & y & En & Body & ->).
destruct(hrow_entry x _ (strlit "bs") bs 72 _ b ls rt(proj1 M)(or_introl eq_refl)Bs En)as(tab & T & Slot).
rewrite Cell in Slot;injection Slot as <-.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En Qz1710.hset_lookup)as ->.
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ (proj1 M) En)as So.
destruct(So _ _ (proj1 mark_shapes))as([[key]| |] & K & Sh);try discriminate Sh.
destruct(So _ _ (proj2 mark_shapes))as([[value]| |] & V & Shv);try discriminate Shv.
destruct Ready as(Low & Width & Wide & Rep).
assert(R:reusable_instance_ready (set_locals ls(dec_clock x)) hp q).
{ split;[exact Low|split;[exact Width|split;[exact Wide|]]].
refine(reusable_contents_frame x (set_locals ls(dec_clock x)) hp hp _ _ _ 3 _ Rep (N.le_refl _) Width Str eq_refl eq_refl _).
intros;reflexivity. }
exact(reusable_set_high (set_locals ls(dec_clock x)) y hp q key value rv R H L M T K V Body).
Qed.

Lemma reader_mark_step {F}(x y:state 64 F) p:
code x=guest_table ->read_mark_state x ->read_only(arithmetic_reader 8)p=true ->
evaluate(p,x)=(None,y) ->code y=guest_table /\read_mark_state y.
Proof.
intros C Ready Check Run.
pose proof(read_only_sound _ (arithmetic_reader_sound 8) p Check x y None C Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)|].
exact(read_mark_transfer x y Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.

Lemma assigned_reader_mark_step {F}(x y:state 64 F) dst args:
code x=guest_table ->read_mark_state x ->
evaluate(panLang.Call(Some(Some(Local,dst),None))(strlit "stor_lookup")args,x)=(None,y) ->
code y=guest_table /\read_mark_state y.
Proof.
intros C Ready Run.
destruct(assignment_call _ _ _ _ _ Run)as(vs & pc & ls & sh & v & u & A & L & E & ->).
rewrite C in L.
pose proof(arithmetic_reader_sound 8 (strlit "stor_lookup") ltac:(vm_compute;reflexivity) vs pc ls sh L
(set_locals ls(dec_clock x))u _ C E)as Eq.
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & B & _).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|].
exact(read_mark_transfer x (set_var dst v(set_locals(locals x)u))Ready(f_equal fst Eq)(f_equal snd Eq)D B).
Qed.

Lemma read_mark_at_site {F}(s y:state 64 F)bs pl rows n bo arr tx log builder msg fence first p args:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
lreach read_storage_body s p y ->calls_here p(strlit "record_pre_state_read")args ->
read_mark_state y.
Proof.
intros M R Sk Order L Here.
cbn[read_storage_body function_body guestFn_get_storage body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b & ls & rt & v & z & En & Body & _ & _ & L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) En skc_lookup)as ->.
pose proof(rt_same s (set_locals ls(dec_clock s)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rc.
pose proof(returning_storage_key_keeps_runtime_tables (set_locals ls(dec_clock s)) z bs pl rows n bo arr tx log builder msg fence first v
(proj1 M) Sk Order Rc Body)as Rz.
set(x:=set_var(strlit "k")v(set_locals(locals s)z))in L.
pose proof(rt_same z x _ _ _ _ _ _ _ _ _ _ _ _ Rz eq_refl eq_refl eq_refl eq_refl)as Rx.
assert(Mx:mapped x)by exact(mapped_preserved _ _ _ _ Body M).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(u & Mark & L)]].
{ rewrite E0 in Here;contradiction. }
{ exfalso;eapply ncall_reach;[|exact L|exact Here];vm_compute;reflexivity. }
pose proof(tx_mark_peer x u bs pl rows n bo arr tx log builder msg fence first Mx Rx Mark)as U.
pose proof(proj1(mapped_preserved _ _ _ _ Mark Mx))as Cu.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b2 & ls2 & rt2 & v2 & z2 & En2 & Body2 & _ & _ & L)].
{ rewrite E0 in Here;destruct Here as[Bad _];discriminate Bad. }
destruct(Qz16f6.reader_entry u z2 (strlit "stor_lookup") _ _ _ _ _ Cu ltac:(vm_compute;reflexivity) En2 Body2)as(Me & Gl & D & B & C).
set(x2:=set_var(strlit "v")v2(set_locals(locals u)z2))in L.
pose proof(read_mark_transfer u x2 U Me Gl D B)as U2.
change(code x2=guest_table)in C.
do 3 (apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(next & Run & L)]];
[rewrite E0 in Here;contradiction|exfalso;eapply ncall_reach;[|exact L|exact Here];vm_compute;reflexivity|
match type of Run with evaluate(panLang.Call _ _ _,_)=_=>destruct(assigned_reader_mark_step _ _ _ _ C U2 Run)as(C' & U') |evaluate(?prog,_)=_=>destruct(reader_mark_step _ _ prog C U2 ltac:(vm_compute;reflexivity) Run)as(C' & U')end;
clear C U2 Run;rename C' into C,U' into U2;clear x2;rename next into x2]).
destruct(seq_head_call _ _ _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity))as(-> & _).
exact U2.
Qed.

Definition world_read_frame {F}(s:state 64 F)(floor:N):=
forall site x args b ls rt z v,
lreach read_storage_body s site x ->calls_here site(strlit "ws_get_storage")args ->
Qz7e.entry_call x(strlit "ws_get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
forall a,floor<=w2n a ->memory z a=memory x a.

Theorem read_frames_from_world {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first floor:
mapped s ->runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
scratchStart<=floor ->world_read_frame s floor ->storage_read_frames s floor.
Proof.
intros M R Sk Order Low World site x f args b ls rt z v L Here [->| ->] En Body.
- pose proof(read_mark_at_site s x bs pl rows n bo arr tx log builder msg fence first site args M R Sk Order L Here)as Q.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))as Mx.
assert(Fn:FLOOKUP guest_table(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(function_body guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En Fn)as ->.
intros a A;exact(pre_state_mark_high (set_locals ls(dec_clock x))z v Mx
(read_mark_transfer x (set_locals ls(dec_clock x))Q eq_refl eq_refl eq_refl eq_refl)Body a(N.le_trans _ _ _ Low A)).
- exact(World site x args b ls rt z v L Here En Body).
Qed.
End Qz1d87.

Module Qz1d88.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz72 Qz464 Qz1d86 Qz1d87 Qz1cc2 Qz1ba1 Qz3 Qz6ac Qz979 Qz16f6 Qz1710 Qz356 Qz1688 Qz17 Qz944 Qz2ff Qz945 Qz1242 Qz31f Qz7e Qz51 Qz466 Qz1233 Qz119b Qz5 Qz100d Qz8b Qz5f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Definition storage_quiet f:=storage_calls f && evm_quiet_fn f.
Example storage_cursor_checks:
invariant_check neutral_statement storage_quiet(function_body guestFn_get_storage)=true /\
invariant_check neutral_statement storage_quiet(function_body guestFn_ws_get_storage)=true /\
invariant_check neutral_statement storage_quiet(function_body guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem storage_cursor_at {F}(s t:state 64 F)root sp q:
mapped s ->scratch_value sp(globals s) ->
invariant_check neutral_statement storage_quiet root=true ->
lreach root s q t ->scratch_value sp(globals t).
Proof.
intros M Ptr Test L.
refine(reflected_lexical_invariant root s (fun x=>scratch_value sp(globals x)) _ (proj1 M)
storage_quiet _ q t Test Ptr L).
- intros x y Eq H;rewrite(f_equal snd Eq:globals y=globals x);exact H.
- intros site f args Ok Here x body ls rt r z At H En Run Flow.
apply andb_true_iff in Ok as[Good Quiet].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(quiet_call_finishes_as_return x z f args body ls rt r (proj1 Mx) Quiet En Run Flow)as(v & ->).
destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
pose proof(fold_property add_arena_routine (@credit_env(scratch_value sp) F) (@extend_credit_env(scratch_value sp)(scratch_unrelated sp) F) storage_helpers storage_seed (storage_seed_env sp))as Env.
exact(Env f Good vs body ls rt Lookup (dec_clock x) z v Mx H Run).
Qed.

Definition world_body:=function_body guestFn_ws_get_storage.
Definition world_leaf f:=f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/
f=strlit "keccak256" \/f=strlit "trie_lookup".
Definition world_allow f:=evm_quiet_fn f && (arithmetic_reader 8 f ||
bool_decide(f=strlit "alloc" \/f=strlit "heap_release" \/f=strlit "rlp_decode_fully" \/world_leaf f)).
Example world_checked:invariant_check neutral_statement world_allow world_body=true.
Proof. vm_compute;reflexivity. Qed.

Lemma release_keeps_memory {F}(s t:state 64 F) args b ls rt v:
code s=guest_table ->Qz7e.entry_call s(strlit "heap_release")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->memory t=memory s.
Proof.
intros C En Run.
assert(Fn:FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One)))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
cbn[function_body guestFn_heap_release body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval _ _)in Run;[|discriminate Run];destruct(is_valid_value _ _ _ _)in Run;[|discriminate Run].
exact(proj1(ret_const _ _ _ _ Run)).
Qed.

Definition world_leaves {F}(s:state 64 F)(floor:N):=
forall site x f args b ls rt z v,
lreach world_body s site x ->calls_here site f args ->world_leaf f ->
Qz7e.entry_call x f args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
unchanged_above x z floor.

Theorem world_high {F}(s t:state 64 F)floor sp ret:
mapped s ->scratch_value sp(globals s) ->w2n sp<=floor ->
(forall site x args,lreach world_body s site x ->calls_here site(strlit "rlp_decode_fully")args ->guest_arenas x) ->
world_leaves s floor ->evaluate(world_body,s)=(Some(panSem.Return ret),t) ->
unchanged_above s t floor.
Proof.
intros M Ptr Bound Arena Leaves Run.
assert(Same:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
unchanged_above s x floor ->unchanged_above s y floor).
{ intros x y D _ _ H a A;rewrite(f_equal fst D:memory y=memory x);exact(H a A). }
refine(checked_lexical_exit world_body s (fun x=>unchanged_above s x floor) Same world_allow _ M world_checked
_ t (fun _ _=>eq_refl) Run Logic.I).
intros site f args Check Here x b ls rt r z At H En Body Flow a High.
apply andb_true_iff in Check as[Quiet Check].
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct(quiet_call_finishes_as_return x z f args b ls rt r (proj1 Mx) Quiet En Body Flow)as(v & ->).
rewrite <-(H a High).
apply orb_true_iff in Check as[Read|Other].
- now rewrite(proj1(Qz16f6.reader_entry x z f args b ls rt _ (proj1 Mx) Read En Body)).
- apply bool_decide_spec in Other as[->|[->|[->|Leaf]]].
+ destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
rewrite(allocating_call_memory vs b ls rt (dec_clock x) z v Lookup (proj1 Mx) Body);reflexivity.
+ now rewrite(release_keeps_memory x z args b ls rt v (proj1 Mx) En Body).
+ destruct(Arena site x args At Here)as(hp & fp & top & P & O).
pose proof(storage_cursor_at s x world_body sp site M Ptr (proj1(proj2 storage_cursor_checks))At)as K.
unfold scratch_value,scratch_key in K;rewrite(proj2(proj2 P))in K;injection K as <-.
destruct(decoder_rlp_result x z (strlit "rlp_decode_fully") args b ls rt _ hp fp top (or_introl eq_refl) Mx P O En Body Logic.I)
as(_ & _ & _ & Keep).
exact(Keep a(N.le_trans _ _ _ Bound High)).
+ exact(Leaves site x f args b ls rt z v At Here Leaf En Body a High).
Qed.

Theorem world_read_at {F}(s:state 64 F) sp floor:
mapped s ->scratch_value sp(globals s) ->w2n sp<=floor ->
(forall x z v,reached read_storage_body s world_body x ->scratch_value sp(globals x) ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->
(forall site y args,lreach world_body x site y ->calls_here site(strlit "rlp_decode_fully")args ->guest_arenas y) /\
world_leaves x floor) ->
world_read_frame s floor.
Proof.
intros M Ptr Bound Sites site x args b ls rt z v L Here En Body.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))as Mx.
assert(Fn:FLOOKUP guest_table(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(world_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Mx) En Fn)as ->.
pose proof(storage_cursor_at s x read_storage_body sp site M Ptr (proj1 storage_cursor_checks)L)as K.
destruct(Sites (set_locals ls(dec_clock x)) z v
(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ L)(Qz1242.call_child _ _ _ _ _ _ _ Here En)) K Body)as(A & W).
exact(world_high (set_locals ls(dec_clock x)) z floor sp v Mx K Bound A W Body).
Qed.
End Qz1d88.

Module Qz1d89.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz35f Qz363 Qz3 Qz1 Qzb3 Qz360 Qzb2 Qz375 Qz46 Qz17 Qz63 Qz3c Qz60 Qz5 Qz49 Qz8b Qz8c Qz5f Qz9f Qz5e Qz199 Qz378 Qz61 Qza0 Qz62 Qz364 Qzb9 Qzae Qz365 Qz5c Qz5d.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

(* Only the predecessor links are needed here. The ranked decoder supplies
   the frame kinds and the lower bounds at each iteration. *)
Inductive below_stack (hi:N)(m:word64->word_lab 64):word64->Prop:=
| below_nil:below_stack hi m(n2w 0)
| below_push:forall q prev,w2n q+88<=hi ->m q=Word prev ->
below_stack hi m prev ->below_stack hi m q.

Lemma below_head hi m q:q<>n2w 0 ->below_stack hi m q ->
w2n q+88<=hi /\exists prev,m q=Word prev /\below_stack hi m prev.
Proof. intros NZ B;inversion B;subst;[contradiction|eauto]. Qed.

Lemma below_transfer fs m m' lo top hi:
witness_chain m lo scratchEnd top fs ->below_stack hi m top ->
(forall a,lo<=w2n a ->m' a=m a) ->below_stack hi m' top.
Proof.
revert top lo;induction fs as[|f fs IH];intros top lo Ch B Keep.
- cbn[witness_chain]in Ch;subst;constructor.
- destruct Ch as(NZ & Low & _ & _ & prev & Link & Tail).
destruct(below_head _ _ _ NZ B)as(End & p & L & Rest).
rewrite Link in L;injection L as <-.
apply(below_push _ _ _ prev End);[rewrite Keep by lia;exact Link|].
eapply IH;[exact Tail|exact Rest|intros;apply Keep;lia].
Qed.

Definition ceiling_state {F}(s:state 64 F)hi:=
(exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=hi) /\
exists top,has_word s top_key top /\below_stack hi(memory s)top.

Lemma decode_cursor_le {F}(s t:state 64 F) hp fp sp root fs:
witness_configuration s hp fp sp root fs 1 ->evaluate(snd witness_loop,s)=(None,t) ->
exists q,FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord q) /\w2n q<=w2n sp.
Proof.
intros(M & Ptr & O & Top & Mode & Chain & Owners & _) E.
rewrite (enter_decode s Mode) in E.
destruct (normal_bind _ _ _ _ _ _ _ E) as (args & pc & ls & rt & val & z & u & Args & L & Run & Tail & ->).
rewrite (proj1 M) in L.
destruct (decode_step_call _ _ _ _ (dec_clock s) z hp fp sp root fs val L M Ptr O Chain Owners Run) as (next & Rise & Post).
set (entry:=set_var (strlit "d") val (set_locals (locals s) z)) in *.
assert (D:FLOOKUP (locals entry) (strlit "d")=Some val) by (unfold entry;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct Post as [(Val & Pt & _)|[(child & Val & _ & Pt & _)|(f & New & _)]].
- rewrite Val in D;rewrite(child_decode_tail entry u _ D Tail);exists sp;exact(conj(proj2(proj2 Pt))(N.le_refl _)).
- rewrite Val in D;rewrite(child_decode_tail entry u _ D Tail);exists sp;exact(conj(proj2(proj2 Pt))(N.le_refl _)).
- destruct New as(q & Val & NZ & Floor & Room & Pt & Ot & Fields & Ch).
rewrite Val in D.
pose proof (record_decode_tail entry u q D Tail) as Install.
assert (T:has_word entry top_key root) by (unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top).
assert (Lim:w2n sp<=scratchEnd) by (destruct O as (_ & _ & _ & _ & B & _);exact B).
destruct(install_witness_state entry u (ValWord(n2w 1)) q root (w2n fp) (w2n sp) scratchEnd fs f D T NZ Floor Room Lim ltac:(vm_compute;discriminate) Fields Ch Install)
as(_ & _ & _ & _ & G & _).
exists q;split;[change(FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord q));rewrite G;exact(proj2(proj2 Pt))|lia].
Qed.

Lemma body_ceiling {F}(s t:state 64 F)hp fp sp root fs mode hi:
witness_configuration s hp fp sp root fs mode -> ceiling_state s hi ->
evaluate(snd witness_loop,s)=(None,t) -> ceiling_state t hi /\ unchanged_above s t hi.
Proof.
intros Config ((sp0 & Ptr & Bound) & r0 & T0 & Stack) Run.
pose proof Config as (M & P & O & Top & Md & Ch & Own & Kind).
rewrite(proj2(proj2 P))in Ptr;injection Ptr as <-.
pose proof(same_local_word s top_key root r0 Top T0)as <-.
assert(Cap:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Space:w2n hp<=w2n sp)by(destruct O as(_ & H & L & R & _);lia).
destruct Kind as[(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- destruct fs as[|f fs];[contradiction|].
destruct(resolve_iteration_decreases s t hp fp sp scratchEnd root f fs 0 M P O Top Md Cap Ch Run)
as(next & m & _ & Pt & _ & NewTop & _ & _ & Other & _).
destruct Ch as(NZ & Lo & Size & _ & prev & Link & Tail).
destruct(below_head _ _ _ NZ Stack)as(End & p & Lk & Rest).
rewrite Link in Lk;injection Lk as <-.
assert(Offset:w2n(root+n2w 80)%w=w2n root+80)by(rewrite frame_slot_offset by lia;lia).
assert(Outside:unchanged_above s t(w2n root+88))by
(intros a H;apply Other;[lia|intros ->;lia]).
split;[|intros a H;apply Outside;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
exists root;split;[exact NewTop|].
apply(below_push _ _ _ prev End).
+ rewrite Other;[exact Link|lia|intros E;apply(f_equal w2n)in E;lia].
+ eapply below_transfer;[exact Tail|exact Rest|exact Outside].
- destruct fs as[|f fs].
+ change(root=n2w 0) in Ch;subst root;rewrite(empty_witness_body s Md Top)in Run.
destruct(assignment_state _ _ _ _ Run)as(w & _ & ->).
split;[|intros a H;reflexivity].
split;[exists sp;exact(conj(proj2(proj2 P))Bound)|].
exists(n2w 0);split;[|constructor].
unfold has_word,top_key;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Top.
+ pose proof Ch as(NZ & Lo & Size & _ & prev & Link & Tail).
destruct(below_head _ _ _ NZ Stack)as(End & p & Lk & Rest).
rewrite Link in Lk;injection Lk as <-.
destruct f as[|slot].
* destruct(extension_iteration_link s t hp fp sp scratchEnd root child fs M P O Top Res Md ltac:(lia) Cap Ch Run)
as(q & L & T & Keep).
rewrite Link in L;injection L as <-.
destruct(extension_iteration_decreases s t hp fp sp scratchEnd root child fs 0 M P O Top Res Md ltac:(lia) Cap Ch Run)
as(_ & _ & _ & _ & Pt & _).
split;[|intros a H;apply Keep;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
exists prev;split;[exact T|].
eapply below_transfer;[exact Tail|exact Rest|intros;apply Keep;lia].
* destruct(proj1 Own)as(br & Br & Fit).
destruct(branch_iteration_decreases s t hp fp sp scratchEnd br root child slot fs 0
M P O Top Res Md Br ltac:(lia) ltac:(lia) Cap Ch Run)as(_ & _ & _ & _ & _ & Pt & _).
pose proof(branch_iteration_frame s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Br ltac:(lia) ltac:(lia) Cap Ch Run)as Keep.
pose proof(branch_iteration_link s t hp fp sp scratchEnd br root child slot fs M P O Top Res Md Br ltac:(lia) ltac:(lia) Cap Ch Run)as L.
split;[|intros a H;apply Keep;lia].
split;[exists sp;exact(conj(proj2(proj2 Pt))Bound)|].
pose proof(below_transfer fs _ (memory t) _ _ _ Tail Rest Keep)as Old.
unfold cursor_link in L;destruct(slot <? 15).
-- destruct L as[T K];exists root;split;[exact T|].
apply(below_push _ _ _ prev End);[rewrite K;exact Link|exact Old].
-- destruct L as(q & Eq & T);rewrite Link in Eq;injection Eq as <-;exists prev;auto.
- destruct(decode_cursor_le s t hp fp sp root fs Config Run)as(next & PtrNext & LE).
destruct(decode_iteration_slice s t hp fp sp root fs M P O Top Md Ch Own Run)as(High & Cases).
pose proof(below_transfer fs _ (memory t) _ _ _ Ch Stack High)as Old.
split;[|intros a H;apply High;lia].
split;[exists next;split;[exact PtrNext|lia]|].
destruct Cases as[(_ & T)|(q & T & _ & Link & Room & _)].
+ exists root;auto.
+ exists q;split;[exact T|eapply below_push;[lia|exact Link|exact Old]].
Qed.

Theorem prefix_ceiling {F}(entry last:state 64 F)rank hi:
witness_ranked entry rank -> ceiling_state entry hi ->
witness_prefix entry last -> unchanged_above entry last hi.
Proof.
intros Ranked Start Trace.
assert(Inv:(exists n,witness_ranked last n) /\ ceiling_state last hi /\ unchanged_above entry last hi).
{ induction Trace as [|s t v Path IH Guard Go Clock Run].
- split;[exists rank;exact Ranked|split;[exact Start|intros a H;reflexivity]].
- destruct IH as ([n [(-> & Stop)|(h & fp & sp & root & fs & mode & C & ->)]] & Safe & Mem).
+ change(eval s (Cmp NotEqual (Var Local go_key) (panLang.Const(n2w 0)))=Some(ValWord v)) in Guard.
cbn [eval] in Guard;rewrite Stop in Guard;injection Guard as <-;contradiction.
+ destruct(witness_body_progress (dec_clock s) t h fp sp root fs mode C Run) as (k & _ & Next).
destruct(body_ceiling (dec_clock s) t h fp sp root fs mode hi C Safe Run)as(End & Keep).
split;[exists k;exact Next|split;[exact End|]].
intros a Fit;rewrite(Keep a Fit);exact(Mem a Fit). }
exact(proj2(proj2 Inv)).
Qed.


Theorem witness_decoder_high {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n sp<=w2n a ->
return_cell s (function_body guestFn__decode_witness_node_body) a (memory s a).
Proof.
intros M P O Fit;apply declarations_cell.
change (drop_declarations (function_body guestFn__decode_witness_node_body)) with (Seq witness_scan (panLang.Return (Var Local (strlit "result")))).
unfold return_cell.
cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp Pval curn Nval mode [= <-] slot [= <-] go [= <-].
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set (entry:=st) end.
assert (Rank:witness_ranked entry (decoder_rank (w2n sp-w2n fp) [] 1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact P|split;[exact O|]]].
assert (Keys:has_word entry top_key (n2w 0) /\ has_word entry empty_mode (n2w 1)).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact (proj1 Keys)|split;[exact (proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry) by constructor.
destruct(evaluate(witness_scan,entry)) as [[res|] u] eqn:L.
- injection E as Eq _;subst res;destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [Bad _];discriminate Bad.
- destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [_ Path].
assert(Safe:ceiling_state entry (w2n sp)).
{ split;[exists sp;exact(conj(proj2(proj2 P))(N.le_refl _))|].
exists(n2w 0);split;[unfold entry,has_word,top_key;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|constructor]. }
pose proof(prefix_ceiling entry u _ _ Rank Safe Path a Fit)as Kept.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E;injection E as _ <-;exact Kept.
Qed.

Lemma mpt_wrapper_high {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
w2n sp<=w2n a ->return_cell s (function_body guestFn__decode_witness_node_mpt) a (memory s a).
Proof.
intros M P O Fit v t E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (e & u & _ & R & ->).
destruct (returned_decl _ _ _ _ _ _ _ R) as (nd & z & _ & T & ->).
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_body")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [set_var set_locals code] in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply return_local_state in Tail;subst z.
match type of Run with evaluate(_,?entry)=_=>exact (witness_decoder_high entry hp fp sp a M P O Fit _ _ Run) end.
Qed.

Lemma witness_node_high {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M Ptr Ord E Fit.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite (proj1 M) in L.
destruct (mark_result pc ls rt s z sp mark L (proj2 (proj2 Ptr)) Call) as [-> ->].
destruct (returned_decl _ _ _ _ _ _ _ Rest) as (e & y & _ & Body & ->).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_mpt")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by (vm_compute;reflexivity).
assert (C:code start=guest_table) by exact (proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct (_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>pose proof(mpt_wrapper_high entry hp fp sp a M Ptr Ord Fit _ _ Run) as Kept end.
assert (NoR:forall (a b:state 64 F) w,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word (set_var (strlit "nd") item (set_locals (locals start) parsed)) (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (extra.OPT_MMAP (eval (set_var (strlit "nd") item (set_locals (locals start) parsed))) [Var Local (strlit "mark")]=Some args') in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 (mapped_preserved _ _ _ _ Run M)) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
apply return_local_state in Finish;subst endst.
change(memory done0 a=memory s a);rewrite Mem;exact Kept.
Qed.
End Qz1d89.

Module Qz1d8a.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz1d89 Qz3 Qz1 Qzb3 Qz37a Qz375 Qz46 Qz4c Qz15f Qz3e Qz17 Qz63 Qz3c Qz1b Qz9ac Qz60 Qz97 Qz5 Qz49 Qz8c Qz5f Qz9f Qz5e Qz199 Qz378 Qz61 Qz131 Qz4b Qz371 Qz9d Qz37b Qz9aa Qzb9 Qza1 Qzae Qza6 Qz365 Qz5c Qz5d.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.

Definition heap_root {F} (s:state 64 F) := has_word s go_key (n2w 0) /\
has_word s empty_mode(n2w 0) /\ exists c,has_word s(strlit "result")c /\ w2n c+32<=scratchStart.
Lemma exit_heap_root {F} (s t:state 64 F) hp fp sp root fs mode:
witness_configuration s hp fp sp root fs mode ->has_word s go_key(n2w 1) ->
evaluate(snd witness_loop,s)=(None,t) -> has_word t go_key(n2w 1) \/ heap_root t.
Proof.
intros C Go Run;pose proof C as (_ & _ & Ord & Top & Md & Ch & _ & Cases).
destruct Cases as [(-> & Nonempty)|[(-> & child & Res & Room)| ->]].
- left;rewrite(enter_resolution s Md) in Run;unfold has_word;rewrite(framed_sound go_key resolve_arm eq_refl s t None Run I);exact Go.
- destruct fs as [|f fs].
+ change(root=n2w 0) in Ch;subst root;rewrite(empty_witness_body s Md Top) in Run.
destruct(assignment_state _ _ _ _ Run) as (w & [= <-] & ->);right.
unfold heap_root,has_word,empty_mode,go_key in *;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Md|exists child;split;[exact Res|destruct Ord as(_ & Bound & _);lia]]].
+ left;rewrite(enter_resume s root Md Top (proj1 Ch)) in Run;unfold has_word;rewrite(framed_sound go_key resume_nonempty eq_refl s t None Run I);exact Go.
- left;rewrite(enter_decode s Md) in Run;unfold has_word;rewrite(framed_sound go_key decode_arm eq_refl s t None Run I);exact Go.
Qed.
Theorem scan_root_high {F} rank (s t:state 64 F) hp a:
witness_ranked s rank ->heap_mark s hp ->has_word s go_key(n2w 1) ->
scratchStart<=w2n a ->evaluate(witness_scan,s)=(None,t) ->
exists child next,has_word t(strlit "result")child /\ a<>(child+n2w 24)%w /\
heap_mark t next /\ w2n hp<=w2n next.
Proof.
revert s t hp;induction rank as [rank IH] using(well_founded_induction N.lt_wf_0).
intros s t hp Ranked Ptr Go Fit E.
destruct Ranked as [(-> & Stop)|(h & fp & sp & root & fs & mode & C & ->)].
- pose proof(same_local_word s _ _ _ Go Stop) as Eq;discriminate.
- assert(H:heap_mark s h) by exact(proj1(proj1(proj2 C)));unfold heap_mark in Ptr,H;rewrite Ptr in H;injection H as <-.
unfold witness_scan in E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
change(eval s(fst witness_loop)) with(eval s(Cmp NotEqual (Var Local go_key)(panLang.Const(n2w 0)))) in E.
cbn [eval] in E;rewrite Go in E;cbn [word_cmp ValWord] in E.
destruct(clock s=?0) eqn:NoClock;[discriminate E|].
destruct(evaluate(snd witness_loop,dec_clock s)) as [[res|] u] eqn:B.
+ pose proof(witness_ordinary _ _ _ B) as Ok;destruct res;try contradiction;discriminate E.
+ destruct(body_heap_frame (dec_clock s) u hp fp sp root fs mode C B) as ([next [U Rise]] & _).
destruct(exit_heap_root (dec_clock s) u hp fp sp root fs mode C Go B) as [On|(Off & Md & child & Res & Room)].
* destruct(witness_body_progress (dec_clock s) u hp fp sp root fs mode C B) as (k & Lt & R).
destruct(IH k Lt u t next R U On Fit E) as (child & final & Result & Other & End & More).
exists child,final;repeat split;assumption || lia.
* change(evaluate(witness_scan,u)=(None,t)) in E;rewrite(stopped_witness u Off) in E;injection E as <-.
exists child,next;repeat split;[exact Res|intros Eq;apply(f_equal w2n) in Eq;rewrite frame_slot_offset in Eq by (assert(scratchStart<=dimword 64)by(vm_compute;discriminate);lia);lia|exact U|exact Rise].
Qed.
Theorem decoder_return_high {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
scratchStart<=w2n a ->
return_cache s (function_body guestFn__decode_witness_node_body) hp a.
Proof.
intros M P O Fit;apply declarations_cache.
change (drop_declarations (function_body guestFn__decode_witness_node_body)) with (Seq witness_scan (panLang.Return (Var Local (strlit "result")))).
unfold return_cache.
cbn [function_body guestFn__decode_witness_node_body body after_declarations].
intros top [= <-] result [= <-] curp Pval curn Nval mode [= <-] slot [= <-] go [= <-].
match goal with |- forall _ _,evaluate(_,?st)=_ -> _ => set (entry:=st) end.
assert (Rank:witness_ranked entry (decoder_rank (w2n sp-w2n fp) [] 1)).
{ right;exists hp,fp,sp,(n2w 0),[],1;split;[|reflexivity].
unfold witness_configuration;split;[exact M|split;[exact P|split;[exact O|]]].
assert (Keys:has_word entry top_key (n2w 0) /\ has_word entry empty_mode (n2w 1)).
{ unfold has_word,entry;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity. }
split;[exact (proj1 Keys)|split;[exact (proj2 Keys)|split;[reflexivity|split;[exact I|right;right;reflexivity]]]]. }

intros v t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
assert(Start:witness_prefix entry entry) by constructor.
destruct(evaluate(witness_scan,entry)) as [[res|] u] eqn:L.
- injection E as Eq _;subst res;destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [Bad _];discriminate Bad.
- destruct(scan_prefix_end _ entry entry Rank Start _ _ L I) as [_ Path].
assert(Go:has_word entry go_key(n2w 1)) by(unfold entry,go_key,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(scan_root_high _ entry u hp a Rank (proj1 P) Go Fit L) as (child & next & Res & Other & Ptr & Rise).
rewrite evaluate_eqn in E;cbn [evaluate_body eval] in E;rewrite Res in E;destruct(_<=?_) in E;[injection E as <- <-|discriminate].
exists child,next;repeat split;assumption || reflexivity.
Qed.
Lemma mpt_wrapper_bound {F} (s:state 64 F) hp fp sp a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
scratchStart<=w2n a ->return_cache s (function_body guestFn__decode_witness_node_mpt) hp a.
Proof.
intros M P O Fit v t E.
destruct (returned_decl _ _ _ _ _ _ _ E) as (e & u & _ & R & ->).
destruct (returned_decl _ _ _ _ _ _ _ R) as (nd & z & _ & T & ->).
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & pc & ls & rt & rv & mid & L & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_body")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node_body,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;cbn [set_var set_locals code] in L;rewrite (proj1 M),D in L;destruct (_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Run with evaluate(_,?entry)=_=>destruct(decoder_return_high entry hp fp sp a M P O Fit _ _ Run) as (child & next & Val & Other & Ptr & Rise) end.
subst rv;lazymatch type of Tail with evaluate(_,?st)=_ => destruct(returned_cached_local st _ (strlit "nd") child _ ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Tail) as (-> & ->) end.
exists child,next;repeat split;assumption || reflexivity.
Qed.

Lemma witness_node_bound {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn__decode_witness_node,s)=(Some(panSem.Return v),t) ->
scratchStart<=w2n a ->exists child next,v=ValWord child /\ a<>(child+n2w 24)%w /\ heap_mark t next /\ w2n hp<=w2n next.
Proof.
intros M Ptr Ord E Fit.
destruct (returned_bind_state _ _ _ _ _ _ _ _ E) as (args & pc & ls & rt & mark & z & u & [= <-] & L & Call & Rest & ->).
rewrite (proj1 M) in L.
destruct (mark_result pc ls rt s z sp mark L (proj2 (proj2 Ptr)) Call) as [-> ->].
destruct (returned_decl _ _ _ _ _ _ _ Rest) as (e & y & _ & Body & ->).
destruct (returned_decl _ _ _ _ _ _ _ Body) as (nd & endst & _ & T & ->).
match type of T with evaluate(_,?entry)=_=>set (start:=entry) in * end.
destruct (after_cleanup_call _ _ _ _ _ _ _ _ _ _ _ T) as (vs & body0 & ls0 & sh & item & parsed & L0 & Run & Tail).
assert (D:FLOOKUP guest_table (strlit "_decode_witness_node_mpt")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One);(strlit "mark",One)],(function_body guestFn__decode_witness_node_mpt,One))) by (vm_compute;reflexivity).
assert (C:code start=guest_table) by exact (proj1 M).
unfold lookup_code in L0;rewrite C,D in L0;destruct (_ && _)%bool;[injection L0 as <- <- <-|discriminate L0].
match type of Run with evaluate(_,?entry)=_=>destruct(mpt_wrapper_bound entry hp fp sp a M Ptr Ord Fit _ _ Run) as (child & next & Val & Other & Hp & Rise) end.
assert (NoR:forall (a b:state 64 F) w,evaluate(panLang.Call (Some(None,None)) (strlit "scratch_release") [Var Local (strlit "mark")],a)<>(Some(panSem.Return w),b)).
{ intros sa b w H;destruct (ordinary_call_exit _ _ _ _ _ H I) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Bad & _);discriminate. }
destruct (seq_return_after _ _ _ _ _ NoR Tail) as (released & Rel & Finish).
destruct (ordinary_call_exit _ _ _ _ _ Rel I) as (args' & pc' & ls' & rt' & v' & done0 & Args & Look & Ran & _ & ->).
assert (Va:has_word (set_var (strlit "nd") item (set_locals (locals start) parsed)) (strlit "mark") sp).
{ unfold start,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
change (extra.OPT_MMAP (eval (set_var (strlit "nd") item (set_locals (locals start) parsed))) [Var Local (strlit "mark")]=Some args') in Args.
cbn [extra.OPT_MMAP eval] in Args;rewrite Va in Args;injection Args as <-.
cbn [set_var set_locals code] in Look;rewrite (proj1 (mapped_preserved _ _ _ _ Run M)) in Look.
destruct (release_result _ _ _ _ _ _ _ Look Ran) as [G Mem].
subst item;lazymatch type of Finish with evaluate(_,?st)=_ => destruct(returned_cached_local st _ (strlit "nd") child _ ltac:(unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Finish) as (-> & ->) end.
exists child,next;repeat split;try assumption;try reflexivity.
change(heap_mark done0 next);unfold heap_mark;rewrite G,FLOOKUP_UPDATE;exact Hp.
Qed.
Lemma install_hash_high {F} (s t:state 64 F) hp fp sp root a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "nd") root -> scratchStart<=w2n a -> a<>(root+n2w 24)%w ->
evaluate(install_root_hash,s)=(None,t) -> memory t a=memory s a.
Proof.
intros M P O Nd Below Away E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & v & z & u & [= <-] & L & Run & Body & ->).
rewrite (proj1 M) in L.
destruct(alloc_array_call (n2w 32) pc ls rt (dec_clock s) z hp fp sp v (proj1 M) P O L Run)
as (-> & Room & Pt & Ot & Mem).
destruct(seq_done _ _ _ _ Body) as (mid & Copy & Store).
set(start:=set_var (strlit "h") (ValWord hp) (set_locals (locals s) z)) in *.
assert(H:has_word start (strlit "h") hp) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(R:has_word start (strlit "nd") root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
assert(C:code start=guest_table) by exact(proj1(mapped_preserved _ _ _ _ Run M)).
change(w2n hp+32<=w2n(heap_next hp (n2w 32))) in Room.
destruct(copy_call_range start mid (Var Local(strlit "h")) (Var Local(strlit "root_hash")) (panLang.Const(n2w 32)) hp 32 C H eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(heap_next hp (n2w 32)));lia) Copy) as (Loc & Preserve).
assert(R':has_word mid (strlit "nd") root) by (unfold has_word;rewrite Loc;exact R).
assert(H':has_word mid (strlit "h") hp) by (unfold has_word;rewrite Loc;exact H).
destruct(stored_word mid u _ (Var Local(strlit "h")) _ _ (increment_eval _ _ _ _ R') H' Store) as (_ & _ & Other).
change(memory u a=memory s a);rewrite Other by exact Away;rewrite Preserve by (right;destruct Ot as(_ & Bound & _);lia).
change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Lemma cache_return_high {F} (s t:state 64 F) hp fp sp root a v :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
has_word s (strlit "nd") root -> scratchStart<=w2n a -> a<>(root+n2w 24)%w ->
evaluate(Seq cache_if (panLang.Return(Var Local(strlit "nd"))),s)=(Some(panSem.Return v),t) ->
memory t a=memory s a.
Proof.
intros M P O Nd Fit Away E.
assert(Fall:forall (u z:state 64 F) w,evaluate(cache_if,u)<>(Some(panSem.Return w),z)).
{ intros u z w R;exact(falls_through_sound cache_if eq_refl _ _ _ R). }
destruct(seq_return_after _ _ _ _ _ Fall E) as (mid & Prefix & Ret).
apply return_local_state in Ret;subst t;change(memory mid a=memory s a).
unfold cache_if in Prefix;rewrite evaluate_eqn in Prefix;cbn [evaluate_body] in Prefix.
destruct(eval s _) as [[[w]| | ]|];try discriminate Prefix;destruct(negb _).
- exact(install_hash_high s mid hp fp sp root a M P O Nd Fit Away Prefix).
- rewrite evaluate_eqn in Prefix;injection Prefix as <-;reflexivity.
Qed.

Theorem public_decoder_high {F} (s t:state 64 F) hp fp sp v a :
mapped s -> arena_pointers s hp fp sp -> ordered_arenas hp fp sp ->
evaluate(function_body guestFn_decode_witness_to_mpt,s)=(Some(panSem.Return v),t) ->
w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros M P O E Fit.
assert(HighAddr:scratchStart<=w2n a)by(destruct O as(_ & _ & B & C & _);lia).
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & empty & z & u & Args & L & Run & Rest & ->).
rewrite (proj1 M) in L.
assert(Pre:Qz97.framed s (set_locals ls(dec_clock s)) hp fp sp)
by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;intros;reflexivity]]]).
pose proof(memeq_frame _ _ _ _ L s _ z hp fp sp empty Pre Run) as Post.
destruct(return_path_split _ (panLang.Return(panLang.Const(n2w 0))) _ _ _ _ eq_refl Rest) as [Early|DB].
- rewrite evaluate_eqn in Early;cbn [evaluate_body eval] in Early;destruct (_<=?_) in Early;try discriminate Early;injection Early as _ <-.
exact(proj2(proj2(proj2(proj2 Post))) a Fit).
- destruct(returned_bind_state _ _ _ _ _ _ _ _ DB) as (vs1 & pc1 & ls1 & rt1 & r & looked & u1 & A1 & L1 & R1 & Next & ->).
cbn [set_var set_locals code] in L1;rewrite (proj1(proj1 Post)) in L1.
lazymatch type of R1 with evaluate(_,?entry)=_=>pose proof(database_lookup_frame _ _ _ _ L1 s entry looked hp fp sp r Post R1) as PostDB end.
destruct PostDB as (M1 & O1 & P1 & Below & High).
lazymatch type of Next with evaluate(_,?entry)=_=>pose proof(after_mpt_guard _ _ _ entry _ _ (proj1 M1) Next) as Decode end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Decode) as (vs2 & pc2 & ls2 & rt2 & nd & parsed & u2 & A2 & L2 & R2 & Cache & ->).
assert(D:FLOOKUP guest_table (strlit "_decode_witness_node")=Some ([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(function_body guestFn__decode_witness_node,One))) by (vm_compute;reflexivity).
unfold lookup_code in L2;cbn [set_var set_locals code] in L2;rewrite (proj1 M1),D in L2;destruct (_ && _)%bool;[injection L2 as <- <- <-|discriminate L2].
lazymatch type of R2 with evaluate(_,?entry)=_=>set(node_entry:=entry) in R2 end.
pose proof(witness_node_high node_entry parsed hp fp sp nd a M1 P1 O1 R2 Fit) as Keep.
destruct(witness_node_bound node_entry parsed hp fp sp nd a M1 P1 O1 R2 HighAddr) as (root & next & -> & Other & H & Rise).
destruct(witness_node_restores node_entry parsed hp fp sp _ M1 P1 O1 R2) as (h & Pt & Ot).
unfold heap_mark in H;rewrite (proj1 Pt) in H;injection H as <-.
match type of Cache with evaluate(_,?st)=_=>set(start:=st) in * end.
assert(Nd:has_word start (strlit "nd") root) by (unfold start,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(cache_return_high start u2 h fp sp root a v (mapped_preserved _ _ _ _ R2 M1) Pt Ot Nd ltac:(lia) Other Cache) as End.
change(memory u2 a=memory s a);rewrite End;change(memory parsed a=memory s a);rewrite Keep;exact(High a Fit).
Qed.
End Qz1d8a.

Module Qz1d8b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1cb9 Qz1658 Qzc31 Qze51 Qz1444 Qz1d8a Qz9fd Qz464 Qz51 Qz16f6 Qz17 Qz5f Qzffd Qz12cf Qz1250 Qz2a0 Qzfb8 Qz8b Qz5 Qz46 Qz3 Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Theorem storage_trie_high {F}(e t:state 64 F) hp fp sp ws item v:
mapped e ->arena_pointers e hp fp sp ->ordered_arenas hp fp sp ->
sourceBase<=w2n ws ->witness_storage_cache e hp ws item ->
evaluate(function_body guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->
unchanged_above e t (w2n sp).
Proof.
intros M P O Ws Cache Run a High.
destruct trie_tables as(Tdec & Tset & Rget).
unfold guestFn_ws_storage_trie in Run;cbn[function_body]in Run.
destruct(dec_peel _ _ _ _ e t _ Run ltac:(discriminate))as(val & u & Ev & _ & Run1 & Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as <-.
set(e1:=set_var(strlit "t")(ValWord(table_address item))e)in *.
destruct(returning_local_binding _ _ _ _ _ e1 u v Run1)as(b1 & ls1 & rt1 & mv & mid & last & En1 & G1 & Edge1 & Tail1 & Eu).
destruct(reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1 & Gm1 & Dm1 & Bm1 & Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in * end.
assert(Mn1:memory_globals n1=memory_globals e)by(unfold n1,memory_globals;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=guest_table)by exact Cm1.
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
subst t u;change(memory u1 a=memory e a).
rewrite (f_equal fst Du:memory u1=memory n1);rewrite(f_equal fst Mn1:memory n1=memory e);reflexivity.
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _ |-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as <-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(returning_local_binding _ _ _ _ _ n1 last v Tail1)as(b2 & ls2 & rt2 & nv & mid2 & last2 & En2 & G2 & Edge2 & Tail2 & Elast).
destruct(checked_scalar_call_argument n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)
as(o2 & Eb2 & _ & _);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in *.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:arena_pointers e2 hp fp sp)by(unfold arena_pointers in *;rewrite Ge2;exact P).
assert(Cache2:witness_storage_cache e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(decoder_retains_witness_cache e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop & Pstop & Span & CacheM).
pose proof(mapped_preserved _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in * end.
assert(Cn2:code n2=guest_table)by exact(proj1 Mm2).
pose proof(fun Hf=>returning_sequence _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3 & Dc & Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3 & ls3 & rt3 & v3 & z3 & En3 & Run3 & Eu3).
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)
as(ot & Eb3 & Eot & Hot);subst b3.
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)
as(ok & _ & Eok & Hok).
destruct(checked_scalar_call_argument n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)
as(ov & _ & _ & Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(table_address item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
cbn[eval lookup_kvar]in Eot;rewrite Lt in Eot;injection Eot as <-.
set(e3:=set_locals ls3(dec_clock n2))in *.
assert(Me3:mapped e3)by exact Mm2.
destruct(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM)as(_ & _ & _ & _ & Ready).
assert(Bound:w2n heap_limit<=w2n a)by
(change(scratchStart<=w2n a);destruct O as(_ & _ & Fp & Sp & _);lia).
pose proof(reusable_set_high e3 z3 stop item ok ov v3
(fresh_instance_is_reusable e3 stop item Ready) Pstop (proj2 Span)
Me3 Hot Hok Hov Run3 a Bound)as Keep.
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(read_only_sound(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(mapped_preserved _ e3 _ _ Run3 Me3)))Rt)as Dr end.
subst t u last u3.
change(memory last2 a=memory e a);rewrite(f_equal fst Dr:memory last2=memory(set_locals(locals n2)z3)).
change(memory z3 a=memory e a);rewrite Keep.
change(memory mid2 a=memory e a);rewrite(public_decoder_high e2 mid2 hp fp sp nv a Me2 P2 O G2 High).
exact(f_equal (fun m=>m a)(f_equal fst Mn1:memory n1=memory e)).
Qed.
End Qz1d8b.

Module Qz1d8c.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz63 Qz3c Qz2f9 Qz4b Qz39b.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz635 Qz196 Qz49 Qze5 Qze6 Qza8 Qz8c Qz4d4 Qz3fa Qza4.
Import Parameters.

Import Qz636 Qz637.
Definition outside_header (frame:heap_assertion)(base:word 64)(size:N):=
forall a,cells frame a ->w2n a < w2n base \/ w2n base+size<=w2n a.

Definition separated_header_tail {F} (header:mlstring) size names p:=
forall (s t:state 64 F) base hp ret frame,
code s=guest_table ->has_word s header base ->scalar_bindings names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n base+size<=w2n hp ->w2n hp<=w2n heap_limit ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
outside_header frame base size ->holds frame(memory s) ->holds frame(memory t).

Lemma separated_tail_decl {F} header size names key e p:
key<>header ->@separated_header_tail F header size (key::names) p ->
@separated_header_tail F header size names (Dec key One e p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(returned_scalar_declaration _ _ _ _ _ _ Run) as(w & u & Tail & Mem);rewrite Mem.
apply(Next (set_var key(ValWord w)s) u base hp ret frame C
(header_local_put _ _ _ _ _ Diff Pointer) (scalar_local_put _ _ _ _ Scalars) Hp Floor Limit Tail Below Saved).
Qed.
Lemma separated_tail_alloc {F} header size names key args p:
key<>header ->@separated_header_tail F header size (key::names) p ->
@separated_header_tail F header size names (DecCall key One(strlit "alloc")args p).
Proof.
intros Diff Next s t base hp ret frame C Pointer Scalars Hp Floor Limit Run Below Saved.
destruct(allocated_returning_binding _ _ _ _ s t ret C Run) as (fresh & bytes & alloc & u & H & Fit & High & M & Ca & G & Arg & Tail & ->).
rewrite Hp in H;injection H as Eq;subst fresh;specialize(Fit Limit).
set(v:=set_locals(locals s)alloc) in *;set(entry:=set_var key(ValWord hp)v) in *.
change(holds frame(memory u)).
apply(Next entry u base (heap_next hp bytes) ret frame Ca
(header_local_put _ _ _ _ _ Diff Pointer) (scalar_local_put _ _ _ _ Scalars));try assumption.
- change(FLOOKUP(globals alloc)(strlit "heap_ptr")=Some(ValWord(heap_next hp bytes)));rewrite G,FLOOKUP_UPDATE;reflexivity.
- lia.
- unfold entry,v;change(holds frame(memory alloc));now rewrite M.
Qed.

Lemma separated_tail_store {F} header size names off e p:
w2n off+8<=size ->scalar_field names e=true ->@separated_header_tail F header size names p ->
@separated_header_tail F header size names (Seq (Store(Op Add[Var Local header;Const off])e)p).
Proof.
intros Offset Scalar Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
destruct(scalar_value _ _ _ Scalar Names) as (v & V).
assert(A:eval s (Op Add[Var Local header;Const off])=Some(ValWord(base+off)%w)) by exact(increment_eval s header base off Ptr).
destruct(seq_return_after _ _ _ _ _ (frame_statement_exit (Store(Op Add[Var Local header;Const off])e) eq_refl) Run)
as (u & Store & Tail).
rewrite evaluate_eqn in Store;cbn [evaluate_body] in Store;rewrite A,V in Store.
cbn [ValWord flatten mem_stores] in Store;unfold mem_store in Store.
destruct(classical_dec _) in Store;[injection Store as <-|discriminate Store].
set(u:=set_memory(combin.UPDATE (base+off)%w v (memory s))s) in *.
refine(Next u t base hp ret frame C Ptr Names Heap Floor Hi Tail Below _).
eapply holds_local;[|exact Hold].
intros a T;unfold u;cbn [memory set_memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _ ) as [Alias|];[|reflexivity].
exfalso;specialize(Below a T);subst a.
unfold word_add in Below;rewrite w2n_n2w,N.mod_small in Below;[lia|pose proof(w2n_lt heap_limit);lia].
Qed.
Lemma separated_tail_return {F} header size names e:@separated_header_tail F header size names (panLang.Return e).
Proof.
intros s t base hp ret frame C Ptr Fields Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run.
destruct(eval s e);[destruct(_<=?_)|];try discriminate Run.
injection Run as _ <-;exact Hold.
Qed.

Lemma separated_tail_clamp {F} header size names key g (constant:word 64) p:
key<>header ->@separated_header_tail F header size names p ->
@separated_header_tail F header size names
(Seq(If g(Assign Local key(Const constant))panLang.Skip)p).
Proof.
intros Diff Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _)) in Run;cbn [evaluate_body] in Run.
destruct(eval s g) as [[[w]| | ]|];try discriminate Run.
destruct(negb _) in Run.
- rewrite(evaluate_eqn(Assign _ _ _)) in Run;cbn [evaluate_body eval] in Run.
destruct(is_valid_value _ _ _ _) in Run;[|discriminate].
assert(Scalars:scalar_bindings names(set_var key(ValWord constant)s)).
{ intros k In;apply(scalar_local_put names key s constant Names k);right;exact In. }
exact(Next (set_var key(ValWord constant)s)t base hp ret frame C
(header_local_put _ _ _ _ _ Diff Ptr) Scalars Heap Floor Hi Run Below Hold).
- rewrite(evaluate_eqn panLang.Skip) in Run;exact(Next s t base hp ret frame C Ptr Names Heap Floor Hi Run Below Hold).
Qed.

Lemma separated_header_constructor {F} header names bytes tail (s t:state 64 F) hp ret frame:
@separated_header_tail F header (w2n bytes) names tail ->
code s=guest_table ->scalar_bindings names s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
evaluate(DecCall header One(strlit "alloc")[Const bytes]tail,s)=(Some(panSem.Return ret),t) ->
outside_header frame hp (w2n bytes) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros Frame C Names Hp Limit Run Below Safe.
destruct(allocated_returning_binding _ _ _ _ s t ret C Run)
as (base & size & mid & fin & H & Fits & Hi & Mem & Code & G & Args & Tail & ->).
rewrite Hp in H;injection H as Eq;subst base.
change(Some[ValWord bytes]=Some[ValWord size]) in Args;injection Args as Eq;subst size.
set(v:=set_locals(locals s)mid) in *;set(entry:=set_var header(ValWord hp)v) in *.
change(holds frame(memory fin)).
apply(Frame entry fin hp (heap_next hp bytes) ret frame Code);try assumption.
- unfold entry,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(header=header));congruence.
- intros k In;apply(scalar_local_put names header v hp Names k);right;exact In.
- unfold entry,v;cbn [set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(Fits Limit).
- unfold entry,v;change(holds frame(memory mid));now rewrite Mem.
Qed.
Lemma separated_table_fields {F}:
@separated_header_tail F (strlit "t") (w2n table_header_bytes)[strlit "key_len";strlit "cap"] fresh_table_fields.
Proof.
cbv [fresh_table_fields function_body guestFn_htab_new body].
repeat first[solve[apply separated_tail_return]|
apply separated_tail_clamp;[discriminate|]|
apply separated_tail_decl;[discriminate|]|
apply separated_tail_alloc;[discriminate|]|
apply separated_tail_store;[vm_compute;discriminate || reflexivity|vm_compute;reflexivity|]].
Qed.

Theorem fresh_table_frames_outside {F} (s t:state 64 F) hp key_len cap ret frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n hp<=w2n heap_limit ->has_word s(strlit "key_len")key_len ->has_word s(strlit "cap")cap ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return ret),t) ->
outside_header frame hp (w2n table_header_bytes) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Heap Limit Key Cap Run Below Safe;rewrite new_table_entry in Run.
apply(separated_header_constructor (strlit "t") [strlit "key_len";strlit "cap"] table_header_bytes fresh_table_fields s t hp ret frame
separated_table_fields C);try assumption.
intros k [<-|[<-|[]]];[exists(panSem.Word key_len);exact Key|exists(panSem.Word cap);exact Cap].
Qed.
End Qz1d8c.

Module Qz1d8d.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.
Import Qzdea Qz6ac Qz6af Qz15bc Qz1553 Qz2f5 Qz6ae Qz9fa Qz50.
Import Parameters SourceSemantics.
Import Qz39b Qz1d8c Qz15cc Qz175c Qz18b7 Qz18b4.

Import Qz52c Qz681 Qz5c9 Qz67a Qz67d Qz5c7 Qz8c Qz1853.
Import list.
Import extra.
Local Opaque evaluate guest_table.
Definition first_written_insert(e:exp 64):prog 64:=Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "written");e;Const(n2w 1)].

Theorem first_written_effect {F}(s t:state 64 F) tab stop e:
mapped s ->has_word s(strlit "written")tab ->created_table s tab stop 20 24 ->
evaluate(first_written_insert e,s)=(None,t) ->
globals t=globals s /\ locals t=locals s /\heap_ptr_at t stop /\
owned_heap_table t stop tab 20 24 (separated_segments no_segments tab 24) /\
forall a,w2n a+8<=w2n tab \/ w2n stop<=w2n a ->memory t a=memory s a.
Proof.
intros M W (Hp & Al & Size & New) Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W in Args;destruct(eval s e)as[val|]eqn:Read in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:B in Look;[|discriminate Look].
injection Look as P L R;subst p ls rt.
apply Bool.andb_true_iff in B as[_ Sh];apply bool_decide_spec in Sh.
inversion Sh as[|a b rest vals E S];subst;inversion S as[|a b rest vals Shape Tail];subst.
destruct(Qz196.shaped_one val(eq_sym Shape))as(k & ->).
match type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(T:has_word en(strlit "t")tab /\has_word en(strlit "key")k /\has_word en(strlit "value")(n2w 1)).
{ unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T & K & V).
destruct(first_owned_table_insert en u tab stop 20 24 no_segments k (n2w 1) rv New ltac:(intros b len H;contradiction) Hp (proj2 Size) M T K V Body)
as(Ptr & Ready & _).
destruct New as(ks & ns & ord & half & Lay & Head & Empty & Min & Ak & An & Ao & End & Sep).
assert(Ix:w2n(n2w 1:word 64)<=2*half)by(change(1<=2*half);lia).
assert(Pos:w2n(n2w 0:word 64)<2*half)by(change(0<2*half);lia).
pose proof(proj1(empty_table_set_ready en u tab _ 20 24 ks ns ord _ _ (Word(n2w 1)) rv M T V Empty Head Ix Pos Lay Body))as G.
split;[exact G|split;[reflexivity|split;[exact Ptr|split;[exact Ready|]]]].
intros addr Outside;apply(empty_setter_outside en u tab _ 20 24 ks ns ord _ _ (Word(n2w 1)) rv M T V Empty Head Ix Pos Lay Body).
unfold outside_table;lia.
Qed.
End Qz1d8d.

Module Qz1d8e.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.
Import Qzdea Qz6ac Qz6af Qz15bc Qz1553 Qz2f5 Qz6ae Qz9fa Qz50.
Import Parameters SourceSemantics.
Import Qz39b Qz1d8c Qz15cc Qz175c Qz18b7 Qz18b4.

Theorem authorization_table_constructor {F}(s t:state 64 F)
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns hp rv:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence (w2n first-w2n fence) ->heap_ptr_at s hp ->sourceBase<=w2n hp ->
has_word s(strlit "key_len")(n2w 20) ->has_word s(strlit "cap")(n2w 8) ->
evaluate(function_body guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->
rv=ValWord hp /\(exists stop,created_table t hp stop 20 24) /\ scan t /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory t a=memory s a.
Proof.
intros scan M Gr Own H Low K C Run.
pose proof(proj1(proj1 Gr))as(h & os & fs & warm & Ptr & A & Hi & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(returned_record_constructor s t hp 20 24 4 rv M H Low Hi A ltac:(vm_compute;reflexivity) K C Run)
as(Id & top & New).
pose proof New as(End & Al & Size & _).
pose proof(constructor_heap_prefix s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[exact Id|split;[now exists top|split;[|intros a [Before|After];[exact(Keep a Before)|]]]].
2:{ exact(fresh_table_frames_outside s t hp _ _ rv (word_points_to a (memory s a)) (proj1 M) H Hi K C Run (fun x Eq=>or_intror (eq_ind_r (fun y=>w2n hp+88<=w2n y) After Eq)) eq_refl). }
refine(registered_scan_message_field s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp top 48
ltac:(lia) ltac:(lia) ltac:(lia) M (proj1 Gr)(proj2 Gr) Own H End Al ltac:(lia) _ D B _).
- intros key InK;pose proof((proj1(forallb_forall _ _))inner_constructor_global_keys key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(run_keeps_key key _ Closed (_,s)(proj1 M) Checked _ _ Run).
- intros a Fit _;exact(Keep a Fit).
Qed.

Import list.
Import extra.
Definition authorization_table_args:list(exp 64):=[Const(n2w 20);Const(n2w 8)].

Local Opaque evaluate guest_table.
Lemma authorization_table_entry {F}(s:state 64 F)p ls rt:
code s=guest_table ->Qz7e.entry_call s(strlit "htab_new")authorization_table_args p ls rt ->
p=function_body guestFn_htab_new /\has_word (set_locals ls(dec_clock s))(strlit "key_len")(n2w 20) /\
has_word (set_locals ls(dec_clock s))(strlit "cap")(n2w 8).
Proof.
intros C (vs & Args & Look & _).
cbn[authorization_table_args extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite C in Look. rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as P L R. subst p ls rt.
split;[reflexivity|split];unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Theorem authorization_table_call {F}(s t:state 64 F)
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns p ls rt rv:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan (set_locals ls(dec_clock s)) ->owns fence (w2n first-w2n fence) ->
Qz7e.entry_call s(strlit "htab_new")authorization_table_args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
exists hp stop,heap_ptr_at s hp /\rv=ValWord hp /\created_table t hp stop 20 24 /\scan t /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory t a=memory s a.
Proof.
intros scan M Gr Own Enter Run.
destruct(authorization_table_entry s p ls rt (proj1 M) Enter)as(-> & K & C).
pose proof(proj1(proj1 Gr))as(hp & os & fs & warm & Ptr & _).
destruct(runtime_builder_write_counts _ bs tx msg fence first owns (proj1(proj1 Gr)))
as(h & row & d & ac & sc & H & _ & _ & _ & (Base & Width & Wide & Rep) & _).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
destruct(reusable_table_contents_segments _ hp _ _ _ _ Rep Base Wide (table_address row)88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Fit).
match type of Run with evaluate(_,?en)=_ =>
destruct(authorization_table_constructor en t bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns hp rv
M Gr Own Ptr ltac:(lia)
K C Run)as(Id & (stop & New) & Scan & Keep) end.
exists hp,stop;exact(conj Ptr(conj Id(conj New(conj Scan Keep)))).
Qed.
End Qz1d8e.

Module Qz1d8f.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.
Import Qzdea Qz6ac Qz6af Qz15bc Qz1553 Qz2f5 Qz6ae Qz9fa Qz50.
Import Parameters SourceSemantics.
Import Qz39b Qz1d8c Qz15cc Qz175c Qz18b7 Qz18b4.

Import Qz1d8e Qz482 Qz484 Qze7a.
Local Opaque evaluate guest_table.
Local Example constructor_safe:evm_safe_callee 4(strlit "htab_new")=true.
Proof. vm_compute;reflexivity. Qed.

Definition authorization_catalog_names {F}(s t:state 64 F):=
forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k.

Theorem authorization_table_binding {F} root (start s t:state 64 F) key q raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
let binding:=DecCall key One(strlit "htab_new")authorization_table_args q in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->reached root start binding s ->
evaluate(binding,s)=(preparation_outcome raised ret,t) ->
exists hp stop next last,heap_ptr_at s hp /\has_word next key hp /\created_table next hp stop 20 24 /\scan next /\
reached root start q next /\evaluate(q,next)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last /\
authorization_catalog_names s next /\(forall k,k<>key ->FLOOKUP(locals next)k=FLOOKUP(locals s)k) /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory next a=memory s a.
Proof.
intros scan binding M Seed Own At Run.
destruct(finished_bind_to_frame raised root start s t key One _ _ q ret (proj1 M)
(evm_safe_callee_sound 4 _ constructor_safe) At Run)as(vs & p & ls & rt & val & mid & last & Args & Look & Call & E & Next & Tail & Frame).
assert(Tick:clock s<>0).
{ intro Z;unfold binding in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look,Z in Run;destruct raised;discriminate. }
assert(Ent:Qz7e.entry_call s(strlit "htab_new")authorization_table_args p ls rt)by(exists vs;auto).
set(en:=set_locals ls(dec_clock s)) in *.
assert(Same:forall (x y:state 64 F),mapped x ->memory y=memory x ->globals y=globals x ->
memaddrs y=memaddrs x ->be y=be x ->scan x ->scan y).
{ intros x y Mx Mem G D B;exact(registered_scan_same_data x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mx Mem G D B Own). }
destruct(authorization_table_call s mid bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns p ls rt val
M (Same s en M eq_refl eq_refl eq_refl eq_refl Seed) Own Ent E)as(hp & stop & H & -> & New & Gr & Keep).
set(next:=set_var key(ValWord hp)(set_locals(locals s)mid))in *.
exists hp,stop,next,last;split;[exact H|split].
- unfold next,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split;[exact New|split;[exact(Same mid next (mapped_preserved _ en _ _ E M) eq_refl eq_refl eq_refl eq_refl Gr)|]].
split;[exact Next|split;[exact Tail|split;[exact Frame|split]]].
+ destruct(authorization_table_entry s p ls rt (proj1 M) Ent)as(-> & _).
intros k I;pose proof((proj1(forallb_forall _ _))inner_constructor_global_keys k I)as Q.
apply Bool.andb_true_iff in Q as[A B];exact(run_keeps_key k _ A (_,en)(proj1 M) B _ _ E).
+ split;[|exact Keep].
intros k Ne;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qz1d8f.

Module Qz1d90.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.
Import Qzdea Qz6ac Qz6af Qz15bc Qz1553 Qz2f5 Qz6ae Qz9fa Qz50.
Import Parameters SourceSemantics.
Import Qz39b Qz1d8c Qz15cc Qz175c Qz18b7 Qz18b4.

Import Qz52c Qz681 Qz5c9 Qz67a Qz67d Qz5c7 Qz8c Qz1853.
Import list.
Import extra.
Import Qz1d8d Qz1d8f Qz66d Qz5c4 Qz98d Qz1a62 Qzd75 Qz14f7 Qz12 Qz2b8.
Local Opaque evaluate guest_table.
Definition prefix_base:word 64:=n2w 88.
Definition auth_table_state {F}(s:state 64 F) tab:=table_state s prefix_base tab 20 24.
Lemma owned_auth_state {F}(s:state 64 F) tab stop:
heap_ptr_at s stop ->aligned 3 stop ->w2n stop<=w2n heap_limit ->sourceBase<=w2n tab ->
owned_heap_table s stop tab 20 24(separated_segments no_segments tab 24) ->auth_table_state s tab.
Proof.
intros Hp Al Hi Base (ks & ns & ord & half & pos & next & _ & Ready & Range & Count & Min & Ak & An & Ao & End).
apply(owned_to_state s stop prefix_base tab 20 24);try assumption.
exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Range(conj Count(conj Min(conj Ak(conj An(conj Ao End)))))))].
intros b len(-> & ->);pose proof Ready as(((Ranges & KeyStart & KeyEnd & _) & _) & _).
destruct Ranges as(NodeStart & NodeEnd & OrderEnd).
unfold table_outside_segment,segment_apart;change(w2n prefix_base)with 88;change sourceBase with 2701131776 in Base;lia.
Qed.
Theorem authorization_table_insert {F}(s t:state 64 F) tab ptr e:
mapped s ->has_word s(strlit "written")tab ->eval s e=Some(ValWord ptr) ->
sourceBase<=w2n ptr ->w2n ptr+27<=w2n tab ->
auth_table_state s tab ->evaluate(first_written_insert e,s)=(None,t) ->
auth_table_state t tab /\ authorization_catalog_names s t /\ locals t=locals s /\
(exists hp top,heap_ptr_at s hp /\heap_ptr_at t top /\w2n hp<=w2n top) /\
forall a,w2n a+8<=w2n tab \/ w2n heap_limit<=w2n a ->memory t a=memory s a.
Proof.
intros M W Key Lower Upper State Run.
assert(Fit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
assert(Cover:forall a,query_words ptr 20 a ->contained_word prefix_base(w2n tab-w2n prefix_base)a).
{ intros a(j & J & ->);unfold contained_word;rewrite (query_cell_address ptr 20 j Fit J);change(w2n prefix_base)with 88;
change sourceBase with 2701131776 in Lower;pose proof(N.div_mod (w2n ptr+j) 8 ltac:(discriminate));
pose proof(N.mod_lt (w2n ptr+j) 8 ltac:(discriminate));lia. }
destruct(table_insert_step s t (strlit "written")e prefix_base tab ptr 20 24 3 M Run W Key ltac:(lia)
(access_key_width _ (or_introl eq_refl)) eq_refl ltac:(lia) (N.le_refl 88) ltac:(change(w2n prefix_base)with 88;change sourceBase with 2701131776 in Lower;lia)
Fit Cover State)as(St & Low & Grow & Loc & Dom & Byte & Code & Names).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & rv & u & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");e;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite W,Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as P L R;subst p ls rt.
match type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(T:has_word en(strlit "t")tab /\has_word en(strlit "key")ptr /\has_word en(strlit "value")(n2w 1)).
{ unfold en,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto. }
destruct T as(T & K & V).
split;[exact St|split].
- intros k InK;destruct InK as[<-|[<-|[<-|[<-|[]]]]];try(apply Names;unfold decoder_catalog_globals;cbn[List.In];tauto).
apply(set_frames_withdrawal_globals en u rv (proj1 M) Body);unfold withdrawal_globals;cbn[List.map List.In];tauto.
- split;[exact Loc|split;[exact Grow|]].
intros a [Below|High].
+ destruct(N.le_gt_cases 88(w2n a))as[InRange|Out].
* apply Low;unfold contained_word;change(w2n prefix_base)with 88;lia.
* assert(Bad:~memaddrs en a).
{ change(~memaddrs s a);rewrite(proj2 M);intros Inside;pose proof(proj1(ordinary_cell a Inside))as FalseRange;change sourceBase with 2701131776 in FalseRange;lia. }
exact(guest_unmapped_cell en u _ _ a (proj1 M) Bad (checked_fun_lookup _ _ _ _ Fn) Body).
+ destruct State as(hp & ar & H & Al & Lim & Ct & Sep).
destruct Ct as(Min & Ak & An & Ao & End & [(Lay & Head & Empty)|(pos & next & Ready & Range & Count)]).
* apply(empty_setter_outside en u tab (n2w 1) 20 24 (array_keys ar) (array_nodes ar) (array_order ar) (n2w 0) (array_capacity ar) (Word(n2w 1)) rv M T V Empty Head ltac:(change(1<=2*array_half ar);lia) ltac:(change(0<2*array_half ar);lia) Lay Body);unfold outside_table;lia.
* pose proof Ready as(((Ranges & _) & _) & _);destruct Ranges as(Lo & Mid & Hi).
exact(public_set_high_cell en u tab hp _ _ _ pos 20 24 _ next (Word(n2w 1)) ptr rv Ready (proj1 Range)(proj2 Range)
ltac:(lia) ltac:(change(2<=2*array_half ar);lia) H ltac:(lia) Lim M T V K (access_key_width _ (or_introl eq_refl))Body a High).
Qed.
End Qz1d90.

Module Qz1d91.
Import Qzd62.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz1853 Qz1d90 Qz6af Qz9fd Qzc2d Qzd60 Qz9f7 Qz67b Qz5c4 Qz162 Qz4b Qz46.
Open Scope N_scope.
Definition auth_row tab a:=Build_table_instance tab 20 3 a.
Definition authorization_tables {F}(s:state 64 F) written second:=
exists hp a b,heap_ptr_at s hp /\aligned 3 hp /\w2n hp<=w2n heap_limit /\
instance_group s hp (below_owns prefix_base written) [auth_row written a;auth_row second b].

Theorem authorization_tables_initial {F}(s:state 64 F)written second stop:
sourceBase<=w2n written ->w2n written+88<=w2n second ->
table_state_in s prefix_base written 20 24 second ->created_table s second stop 20 24 ->
authorization_tables s written second.
Proof.
intros Base Order (hp & a & H & Al & Max & First & Apart & End) New.
pose proof(created_state s prefix_base second stop 20 24 New ltac:(change(w2n prefix_base)with 88;change sourceBase with 2701131776 in Base;lia))
as(hp2 & b & H2 & _ & _ & Second & _).
unfold heap_ptr_at in H,H2;rewrite H in H2;injection H2 as <-.
set(x:=auth_row written a);set(y:=auth_row second b);exists hp,a,b;split;[exact H|split;[exact Al|split;[exact Max|]]].
change(instance_group s hp (below_owns prefix_base written)[x;y]).
assert(Wid:table_key_width 20)by exact(access_key_width _ (or_introl eq_refl)).
assert(Wide:8<=24)by lia.
assert(B2:sourceBase<=w2n second)by lia.
assert(X:instance_ready s hp x)by exact(conj Base(conj Wid(conj Wide First))).
assert(Y:instance_ready s hp y)by exact(conj B2(conj Wid(conj Wide Second))).
assert(Ax:apart_from(below_owns prefix_base written)x).
{ apply(proj2(apart_as_segments _ _));intros d k (-> & ->);exact Apart. }
assert(Lo:w2n prefix_base<=w2n written)by(change(w2n prefix_base)with 88;change sourceBase with 2701131776 in Base;lia).
assert(Ay:apart_from(below_owns prefix_base written)y).
{ intros d k c len (-> & ->) Seg;left;pose proof(proj1(instance_span s hp y c len Y Seg))as Low;change(w2n second<=w2n c)in Low;lia. }
assert(XY:apart_from(instance_segments x)y).
{ intros d k c len Sd Sc;left;pose proof(End d k Sd);pose proof(proj1(instance_span s hp y c len Y Sc))as Low;change(w2n second<=w2n c)in Low;lia. }
split.
- intros z [<-|[<-|[]]];auto.
- intros z v [<-|[<-|[]]][<-|[<-|[]]] Ne;try contradiction;auto using apart_instances.
Qed.

Theorem authorization_tables_frame {F}(s t:state 64 F)written second hp top:
authorization_tables s written second ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->
w2n hp<=w2n top<=w2n heap_limit ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n written<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
w2n written<=w2n second ->authorization_tables t written second.
Proof.
intros(h & a & b & H & A & Cap & Gr) Hp Top Al Sz Dom Byte Mem Order.
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists top,a,b;split;[exact Top|split;[exact Al|split;[lia|]]].
apply(group_data_frame s t hp top _ _ Gr (proj1 Sz) Dom Byte).
intros row d k cell Row Seg (Lo & Hi);pose proof(proj1(proj1 Gr row Row))as Ready.
destruct(instance_span s hp row d k Ready Seg)as(Low & End).
apply Mem;[|lia];destruct Row as[<-|[<-|[]]];cbn[auth_row table_address]in Low;lia.
Qed.

Lemma authorization_tables_floor {F}(s:state 64 F)written second hp:
authorization_tables s written second ->heap_ptr_at s hp ->w2n written+88<=w2n hp.
Proof.
intros(h & a & b & H & A & Cap & Gr) Hp;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exact(proj2(instance_span s hp (auth_row written a) written 88
(proj1(proj1 Gr _ (or_introl eq_refl)))(or_introl(conj eq_refl eq_refl)))).
Qed.
End Qz1d91.

Module Qz1d92.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qzfb8 Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefd Qz657 Qzd6c Qz17c2 Qz51 Qz50 Qz1250 Qz5 Qz7e Qzd78 Qz9fa Qz19d.
Import lemmas.
Import Qz19f7 Qzf0b Qzd66 Qzc30 Qz183 Qz6b0 Qz889 Qzd6b Qz1627 Qze7e Qz481 Qz482 Qz1247.

Import Qz1c93 Qz316 Qz319 Qz43b Qz31c Qz31a Qz31f Qz1840 Qz5dd Qz78e Qz40a Qz1ad Qz2f4 Qz431 Qz43c Qz1233 Qz100d Qz2ff Qz1a3 Qz7e.

Definition witness_optional:=function_body guestFn_ws_get_account_optional.
Example witness_frontier_checks:
check_marks [] witness_optional=true /\ writes_other_heap witness_optional=true /\
excludes_site mem_init_mark after_memory_init witness_optional=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem witness_heap_frontier {F}(s t:state 64 F) hp out:
code s=guest_table ->base_addr s=n2w sourceBase ->heap_ptr_at s hp ->
sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(witness_optional,s)=(out,t) ->heap_resumes out ->
exists top,heap_ptr_at t top /\ aligned 3 top /\ w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros C Base H Low A Cap Run Resume.
destruct witness_frontier_checks as(Marks & Pure & No).
assert(Init:heap_in_range s).
{ exists hp;split;[exact H|split;[exact Low|split;[exact Cap|exact A]]]. }
assert(Rel:releases_in_range_from witness_optional s 0).
{ apply(all_release_values_valid witness_optional s C Marks);intros lower Old key sh tail st Visit Bound.
exact(reached_heap_observer witness_optional s lower C Base Old Init Pure _ st Visit eq_refl Bound). }
destruct(heap_run_post witness_optional s 0 C Base Rel (witness_optional,s) (reached_root _ _)Pure _ t Run Resume (N.le_0_l _)Init)
as(top & Top & _ & _ & Al).
assert(Floor:allocated_through (w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(resuming_marked_heap_floor _ _ _ _ _ C Marks Pure No Floor Run Resume)as(h & Ptr & Size).
rewrite Top in Ptr;injection Ptr as <-;exists top;auto.
Qed.
End Qz1d92.

Module Qz1d93.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import list.
Import Qzd6b Qz170e Qzd62 Qz170d Qzefc Qzf0a Qzdb Qz3 Qz16f3 Qz2a5 Qzf16 Qz17e Qz16f6 Qz16f1 Qz1704 Qz1719 Qz1710 Qz16f5 Qz16ff Qz16f8 Qz46 Qze5 Qz941 Qz16e9 Qz1688 Qzf1d Qz17 Qzdfe Qzded Qz63 Qz3c Qz1686 Qz31f Qz843 Qz1684 Qz1a99 Qzdea Qzd6c Qz5 Qz67b Qz1227 Qz9fd Qzf76 Qz100d Qz9ec Qz6b7 Qz170f Qz6b0 Qze55 Qze1d Qz8c Qz4b Qz16ea.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

(* The frame and message links let us use the owned storage-key interval
   even when the warm table has relocated its arrays. *)
Import Qz1cc3 Qz1cc4.
Section Sload.
Context {F:Type}(h:state 64 F)(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first ev kb:word 64).
Definition sinv(x:state 64 F):=mapped x /\runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first /\
(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)sk_key=Some(ValWord(block_key_address bs))) /\child_message_links x ev msg.
Hypotheses(M:mapped h)(Rh:runtime_message_tables h bs pl rows n bo arr tx log builder msg fence first)
(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))(Fr:frame_record ev)(Links:child_message_links h ev msg)
(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))(K88:88<=w2n kb)(KB:w2n kb+128<=w2n bs)
(Sk:FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)))(Order:storage_key_order bs tx).
Definition link_cell(a:word 64):=a=(ev+n2w 168)%w \/a=(ev+n2w 176)%w \/a=(msg+n2w 152)%w \/a=(msg+n2w 160)%w.
Lemma links_keep(x y:state 64 F):child_message_links x ev msg ->(forall a,link_cell a ->memory y a=memory x a) ->child_message_links y ev msg.
Proof.
intros(L1 & L2) K;unfold child_message_links,load_table in *.
rewrite(K(ev+n2w 168)%w ltac:(left;reflexivity)),(K(ev+n2w 176)%w ltac:(right;left;reflexivity)),
(K(msg+n2w 152)%w ltac:(right;right;left;reflexivity)),(K(msg+n2w 160)%w ltac:(right;right;right;reflexivity));split;assumption.
Qed.
(* Every link cell lies at or above tx and is a fixed offset of ev or msg. *)
Lemma link_bounds a:link_cell a ->w2n tx<=w2n a /\(w2n a=w2n ev+168 \/w2n a=w2n ev+176 \/w2n a+8<=w2n ev).
Proof.
pose proof Rh as(hp & _ & _ & _ & Py & _ & Hy & BsTx & TxF & FM & MF & FH & _).
pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi;change scratchStart with 2952790016 in EvLo.
rewrite limit_val in Hy.
intros[->|[->|[->| ->]]];rewrite frame_slot_offset by(first[change(dimword 64)with 18446744073709551616;lia|pose proof(w2n_lt first);lia]);lia.
Qed.
Lemma rfq_of(x:state 64 F):runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->
rfq x bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb).
Proof. intros Rx;exact(key_apart_rfq x _ _ _ _ _ _ _ _ _ _ _ _ ev kb(key_apart_from_tables x _ _ _ _ _ _ _ _ _ _ _ _ _ Rx(key_apart_actual x _ _ _ _ _ _ _ _ _ _ _ _ _ K88 KB))). Qed.
(* A step that keeps globals, the memory domain and every cell outside a write set W preserves sinv when W misses the layout and link cells. *)
Lemma sinv_step(x t:state 64 F)(W:word 64->Prop):sinv x ->code t=guest_table ->globals t=globals x ->memaddrs t=memaddrs x ->be t=be x ->
(forall a,~W a ->memory t a=memory x a) ->(forall a,tstore_side ev kb a ->~W a) ->(forall a,link_cell a ->~W a) ->sinv t.
Proof.
intros(Mx & Rx & Gx & Lx) C G D B Keep Sl Ll.
split;[split;[exact C|rewrite D;exact(proj2 Mx)]|].
split;[exact(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_same x t _ _ _ _ _ _ _ _ _ _ _ _ _(rfq_of x Rx)G D B(fun a Sa=>Keep a(Sl a Sa))))|].
split;[rewrite G;exact Gx|exact(links_keep x t Lx(fun a La=>Keep a(Ll a La)))].
Qed.


Lemma ev_off a k:k<=184 ->(tstore_side ev kb a \/link_cell a) ->k<>168 ->k<>176 ->a<>(ev+n2w k)%w.
Proof.
intros K[S|Lc] N1 N2 Q;subst a.
- destruct S as(S & _);pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchStart with 2952790016 in S,EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite frame_slot_offset in S by(change(dimword 64)with 18446744073709551616;lia);lia.
- pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchEnd with 2965299200 in EvHi.
destruct(link_bounds _ Lc)as(_ & B);rewrite frame_slot_offset in B by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
(* Cold-path row facts: the frame's warm tables are truncate-ready, apart from the key buffer kb. *)
Definition cold(x:state 64 F):=exists fl a b,child_access_rows x fl ev a b /\w2n fl<=w2n heap_limit /\
apart_from(fun c l=>c=kb /\l=32)a /\apart_from(fun c l=>c=kb /\l=32)b.
Lemma ev_high k:k<=184 ->w2n heap_limit<=w2n(ev+n2w k)%w.
Proof.
intros K;pose proof(frame_record_room ev Fr)as(EvHi & EvLo);change scratchStart with 2952790016 in EvLo;change scratchEnd with 2965299200 in EvHi.
rewrite limit_val,frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma cold_step(x t:state 64 F)(W:word 64->Prop):cold x ->memaddrs t=memaddrs x ->be t=be x ->(forall a,~W a ->memory t a=memory x a) ->
(forall a,link_cell a ->~W a) ->(forall a,W a ->w2n heap_limit<=w2n a \/~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a)) ->cold t.
Proof.
intros(fl & a & b & (Pa & Pb & Wa & Wb & Ra & Rb & Ap & Ca & Cb) & Fl & Ka & Kb2) D B Keep Lw Ww.
assert(L168:load_table(memory t)ev 168=load_table(memory x)ev 168)by(unfold load_table;f_equal;apply Keep;apply Lw;left;reflexivity).
assert(L176:load_table(memory t)ev 176=load_table(memory x)ev 176)by(unfold load_table;f_equal;apply Keep;apply Lw;right;left;reflexivity).
assert(Tr:forall r,truncate_row x fl r ->apart_from(fun c l=>c=kb /\l=32)r ->truncate_row t fl r).
{ intros r Row Sep;pose proof Row as((Base & Width & Wide & Contents) & _).
apply(truncate_row_segments x t fl r Row D B);intros base len cell Seg Cn;apply Keep;intros Wc.
pose proof(Sep kb 32 base len(conj eq_refl eq_refl)Seg)as Sa.
pose proof(reusable_table_contents_segments x fl _ _ _ _ Contents Base Wide base len Seg)as(_ & _ & End).
unfold contained_word,segment_apart in *;destruct(Ww cell Wc)as[H|H];lia. }
exists fl,a,b;split;[split;[rewrite L168;exact Pa|split;[rewrite L176;exact Pb|split;[exact Wa|split;[exact Wb|split;[exact(Tr a Ra Ka)|split;[exact(Tr b Rb Kb2)|exact(conj Ap(conj Ca Cb))]]]]]]|].
split;[exact Fl|split;[exact Ka|exact Kb2]].
Qed.
(* The cold-path call: warm_storage_key inserts the key into the inherited storage warm table and keeps sinv. *)
Local Definition saved (x:state 64 F) ws item:=
cache_prefix x ws item kb bs pl rows n bo arr tx log builder msg fence first.
Local Definition reads (x:state 64 F) ws item:=
cached_layout ws item x bs pl rows n bo arr tx log builder msg fence first.
Local Definition forwards (x y:state 64 F):=forall ws item,saved x ws item ->reads y ws item.

Theorem wsk_sinv(x z:state 64 F):sinv x ->cold x ->
evaluate(panLang.Call(Some(None,None))(strlit "warm_storage_key")[Var Local(strlit "target");Var Local(strlit "key")],x)=(None,z) ->sinv z /\forwards x z.
Proof.
intros(Mx & Rx & Gx & Lx)(fl & a & b & Car & _ & _ & _) E.
pose proof(proj1 Mx)as C.
pose proof Car as(_ & Pb0 & _ & Wb0 & _).
destruct(ordinary_call_exit _ _ x z None E Logic.I)as(vs & p & ls & rt & v & u & _ & Lk & Run & _ & ->).
unfold lookup_code in Lk;rewrite C,wsk2_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
set(c:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs))(dec_clock x))in *.
cbn[function_body guestFn_warm_storage_key body]in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=guest_table)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=guest_table)by exact C;rewrite Cst,skc_lookup in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(block_key_address bs)))by exact(proj2 Gx).
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(returning_storage_key_is_buffer c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(storage_key_range c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(rt_same x c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(returning_storage_key_keeps_runtime_tables c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(key_buffer_child_rows c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(child_access_rows_frame x c1 fl ev a b eq_refl Car)Lx Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(block_key_address bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(ordinary_call_exit _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=guest_table)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact(proj1 Gx)).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(block_key_address bs)))by(unfold x1;lk;reflexivity).
destruct(hset_entry x1 ev(block_key_address bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:table_address b=tab)by(rewrite Pb1;unfold load_table;change(memory z1)with(memory x1);unfold gas_cell in Slot;rewrite Slot;reflexivity).
assert(Field:gas_cell e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(table_address b)).
{ unfold gas_cell in *;cbn[owner_record record_offset];rewrite Tb;exact(theword_cell x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first)
by exact(rt_same z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(rollback_warm_members e hp fl ev msg old fresh warm a b _ Wm Gr(child_access_rows_frame z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Member:List.In b ((old++fresh)++warm))by(rewrite Warm;apply in_or_app;right;cbn;auto).
pose proof(rollback_sk_buffer_resident_query e bs pl rows n bo arr tx log builder msg fence first hp old fresh warm b
Layout Member ltac:(rewrite Wb0;lia))as Key.
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]).
rewrite<-Tb in T.
pose proof(runtime_resident_set e u2 bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 160 52 56 4)b hp(block_key_address bs)(n2w 1)v2
Re warm160 Field Tb2 Hp Al Lim Key Me T K V Run2)as Ru2.
assert(Keep:forall c len, message_table_regions bs pl rows n bo arr tx log builder fence first c len ->
forall w,contained_word c len w ->memory u2 w=memory e w).
{ intros base0 len Own w Cell.
apply(separated_row_set_word e u2 hp b _ _ v2 w(proj1 Tb2)Hp Lim Me T K V Run2).
destruct(Bounds _ _ Own)as(Lo & Size & End).
exists base0,len;split;[exact Lo|split;[exact Size|split;[exact End|split;[|exact Cell]]]].
exact(proj1(apart_as_segments _ b)(proj2(proj1 Gr b Member)) _ _ Own). }
pose proof(arbitrary_key_set_high e u2 hp b _ _ v2 Tb2 Hp Lim Me T K V Run2)as High.
destruct(setter_layout_globals e u2 hp v2 Me Hp Al Lim Run2)as(Keys & _).
pose proof(full_globals_sound sk_key _(preserves_key_sound sk_key 8)_ sk_setter_check e u2 _(proj1 Me)Run2)as Gsk.
destruct(evaluate_invariants _ _ _ _ Run2)as(D2 & _ & B2 & _).
assert(C2:code u2=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run2)Cx1).
destruct(ret_const _ _ _ _ Er)as(Mu & Gu & Du & Bu & Cu).
cbn[set_locals memory globals memaddrs be code]in Mu,Gu,Du,Bu,Cu.
pose proof Re as(hq & oq & fq & wq & Hq & _ & LimH & _ & _ & FM & MF & FH & _).
pose proof(frame_record_room ev Fr)as(EvHi & EvLo).
unfold leave_local;cbn[set_locals].
match goal with |- sinv ?zz /\_=>
assert(Mz:memory zz=memory u1)by reflexivity;assert(Gz:globals zz=globals u1)by reflexivity;
assert(Dz:memaddrs zz=memaddrs u1)by reflexivity;assert(Bz:be zz=be u1)by reflexivity;assert(Cz:code zz=code u1)by reflexivity;
set(zv:=zz)in * end.
split.
2:{ intros ws item Input.
pose proof(cache_prefix_frame x e ws item kb bs pl rows n bo arr tx log builder msg fence first Input K88 KB Order
G1 D1 B1 (fun addr _ _=>U1 addr))as Start.
destruct Start as(Cache & Away & _ & ht & os & fs & ws' & Lay & Apart).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rows & Group & _).
destruct(rollback_warm_members e ht fl ev msg os fs ws' a b _ Rows Group
(child_access_rows_frame z1 e fl ev a b eq_refl Car1)Lz1)as(Ews & _).
assert(Bin:List.In b ws')by(rewrite Ews;cbn;auto).
pose proof(warm_set_cache e u2 ws item bs pl rows n bo arr tx log builder msg fence first ht os fs ws' b _ _ v2
Lay Cache (fun r I=>Apart r(in_or_app _ _ _ (or_introl I))) Bin
(Apart b(in_or_app _ _ _ (or_intror Bin))) Me T K V Run2 Ru2)as Post.
exact(cached_key_frame u2 zv ws item bs pl rows n bo arr tx log builder msg fence first
Post Away Order (eq_trans Gz Gu)(eq_trans Dz Du)(eq_trans Bz Bu)(fun addr _=>f_equal (fun mem=>mem addr)(eq_trans Mz Mu))). }
split;[split;[rewrite Cz,Cu;exact C2|rewrite Dz,Du,D2;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 Mx)]|].
split;[exact(rt_same u2 zv _ _ _ _ _ _ _ _ _ _ _ _ Ru2(eq_trans Mz Mu)(eq_trans Gz Gu)(eq_trans Dz Du)(eq_trans Bz Bu))|].
split.
- rewrite Gz,Gu;split.
+ rewrite(Keys(strlit "ev")ltac:(cbn;tauto));exact Ev1.
+ rewrite Gsk;change(FLOOKUP(globals z1)sk_key=Some(ValWord(block_key_address bs)));rewrite G1;exact(proj2 Gx).
- apply(links_keep e zv Lz1);intros a0 La;rewrite Mz,Mu.
destruct La as[-> |[-> |[-> | ->]]].
+ apply High;exact(ev_high 168 ltac:(lia)).
+ apply High;exact(ev_high 176 ltac:(lia)).
+ apply(Keep fence(w2n first-w2n fence) ltac:(right;split;reflexivity));unfold contained_word;rewrite limit_val in LimH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
+ apply(Keep fence(w2n first-w2n fence) ltac:(right;split;reflexivity));unfold contained_word;rewrite limit_val in LimH;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Hypothesis Cold:cold h.
Ltac snc E0 Hc Hg:=rewrite E0 in Hc;cbn[calls_here]in Hc;first[(destruct Hc as[Q _];destruct Hg as[Hg|Hg];rewrite Hg in Q;vm_compute in Q;discriminate Q)|destruct Hc].
(* Every reached warm_storage_key / get_storage call in op_sload sees sinv. *)
Theorem sload_calls_with_cold(y:state 64 F)(q:prog 64) g args:lreach(function_body guestFn_op_sload)h q y ->calls_here q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y /\(g=strlit "get_storage" ->forwards h y) /\(g=strlit "warm_storage_key" ->cold y).
Proof.
intros L Hc Hg.
pose proof(proj1 M)as C.
assert(S0:sinv h)by(split;[exact M|split;[exact Rh|split;[exact(conj Ev Sk)|exact Links]]]).
pose proof Rh as(hp0 & _ & _ & _ & Py & _ & Hy & BsTx & TxF & FM & MF & FH & _).
assert(Kfit:w2n kb+32<=dimword 64)by(pose proof(w2n_lt tx);lia).
cbn[function_body guestFn_op_sload body]in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[snc E0 Hc Hg|].
destruct(pop_call h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1 & D1 & B1 & C1 & M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
assert(S1:sinv x1).
{ refine(sinv_step h x1(fun a=>a=(ev+n2w 16)%w)S0(eq_trans C1 C)G1 D1 B1 _ _ _).
- intros a Na;exact(M1 a Na).
- intros a Sa Q;exact(ev_off a 16 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q). }
assert(Q1:cold x1).
{ refine(cold_step h x1(fun a=>a=(ev+n2w 16)%w)Cold D1 B1(fun a Na=>M1 a Na)_ _).
- intros a La Q;exact(ev_off a 16 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q).
- intros a ->;left;exact(ev_high 16 ltac:(lia)). }
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v2 & Ev2 & _ & L)];[snc E0 Hc Hg|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as <-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
assert(Q2:cold x2)by(destruct Q1 as(fl & a & b & Car & Rest);exists fl,a,b;exact(conj(child_access_rows_frame x1 x2 fl ev a b eq_refl Car)Rest)).
assert(S2:sinv x2)by(destruct S1 as(Ma & Ra & Ga & La);split;[exact Ma|split;[exact(rt_same x1 x2 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);snc E0 Hc Hg|].
destruct(u256_call x2 x3 _ _ kb ltac:(exact(proj1(proj1 S2)))ltac:(unfold x2;lk;reflexivity)Kfit E3)as(G3 & D3 & B3 & C3 & L3 & M3).
assert(S3:sinv x3).
{ refine(sinv_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))S2 ltac:(rewrite C3;exact(proj1(proj1 S2)))G3 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a(_ & Sa) Q;exact(Q Sa).
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T & _);lia. }
assert(Q3:cold x3).
{ refine(cold_step x2 x3(fun a=>~(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))Q2 D3 B3 _ _ _).
- intros a Na;apply M3;destruct(classic(w2n a+8<=w2n kb \/w2n kb+32<=w2n a))as[O|O];[exact O|contradiction].
- intros a La Q;apply Q;right;destruct(link_bounds _ La)as(T & _);lia.
- intros a Wa;right;exact Wa. }
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v4 & _ & _ & L)];[snc E0 Hc Hg|].
set(x4:=set_var(strlit "target")v4 x3)in L.
assert(Q4:cold x4)by(destruct Q3 as(fl & a & b & Car & Rest);exists fl,a,b;exact(conj(child_access_rows_frame x3 x4 fl ev a b eq_refl Car)Rest)).
assert(S4:sinv x4)by(destruct S3 as(Ma & Ra & Ga & La);split;[exact Ma|split;[exact(rt_same x3 x4 _ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)|split;[exact Ga|exact La]]]).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(b5 & ls5 & rt5 & v5 & z5 & En5 & Run5 & _ & _ & L)];[snc E0 Hc Hg|].
assert(C4:code x4=guest_table)by exact(proj1(proj1 S4)).
pose proof(Qz1688.lookup_body x4 _ _ _ _ _ _ _ _ C4 En5 iwsk_lookup)as ->.
assert(Sk4:FLOOKUP(globals(set_locals ls5(dec_clock x4)))sk_key=Some(ValWord(block_key_address bs))).
{ change(FLOOKUP(globals x4)sk_key=Some(ValWord(block_key_address bs)));destruct S4 as(_ & _ & Ga & _);exact(proj2 Ga). }
destruct(iwsk_frame(set_locals ls5(dec_clock x4))z5 v5(block_key_address bs)C4 Sk4 ltac:(destruct Order;pose proof(w2n_lt tx);lia)Run5)as(G5 & D5 & B5 & C5 & M5 & R5f).
set(x5:=set_var(strlit "warm")v5(set_locals(locals x4)z5))in L.
assert(P5:forall ws item,saved h ws item ->saved x5 ws item).
{ intros ws item Start.
pose proof(cache_prefix_frame h x2 ws item kb bs pl rows n bo arr tx log builder msg fence first
Start K88 KB Order G1 D1 B1 ltac:(intros a Low _ _;apply M1;intros ->;pose proof(ev_high 16 ltac:(lia));lia))as P2.
pose proof(cache_prefix_frame x2 x4 ws item kb bs pl rows n bo arr tx log builder msg fence first
P2 K88 KB Order G3 D3 B3 (fun a _ Outside _=>M3 a Outside))as P4.
exact(cache_prefix_frame x4 x5 ws item kb bs pl rows n bo arr tx log builder msg fence first
P4 K88 KB Order G5 D5 B5 (fun a _ _=>M5 a)). }
assert(S5:sinv x5).
{ destruct S4 as(Ma & Ra & Ga & La).
split;[split;[exact C5|change(memaddrs z5=ordinaryDomain);rewrite D5;exact(proj2 Ma)]|].
split;[exact(rt_same z5 x5 _ _ _ _ _ _ _ _ _ _ _ _(R5f bs pl rows n bo arr tx log builder msg fence first eq_refl Order
(rt_same x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl))eq_refl eq_refl eq_refl eq_refl)|].
split;[change(FLOOKUP(globals z5)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals z5)sk_key=Some(ValWord(block_key_address bs)));rewrite G5;exact Ga|].
apply(links_keep x4 x5 La);intros a Lc;change(memory z5 a=memory x4 a);apply M5;right.
destruct(link_bounds _ Lc)as(T & _);destruct Order;lia. }
assert(Q5:cold x5).
{ destruct S4 as(Ma & Ra & Ga & La);destruct Q4 as(fl & a & b & Car & Fl & Ka & Kb2).
destruct(key_buffer_child_rows(set_locals ls5(dec_clock x4))z5 bs pl rows n bo arr tx log builder msg fence first ev fl a b
(rt_same x4(set_locals ls5(dec_clock x4))_ _ _ _ _ _ _ _ _ _ _ _ Ra eq_refl eq_refl eq_refl eq_refl)
(child_access_rows_frame x4(set_locals ls5(dec_clock x4))fl ev a b eq_refl Car)La Fr Order D5 B5 M5)as(Car5 & _).
exists fl,a,b;split;[exact(child_access_rows_frame z5 x5 fl ev a b eq_refl Car5)|].
split;[exact Fl|split;[exact Ka|exact Kb2]]. }
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x6 & E6 & L)]];[snc E0 Hc Hg| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[snc E0 Hc Hg|];destruct(negb _).
- destruct(call_leaf _ _ _ _ _ L)as(E0 & _);snc E0 Hc Hg.
- apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x7 & E7 & L)]];[snc E0 Hc Hg|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);snc E0 Hc Hg|].
destruct(charge_call x5 x7 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_ & _ & Ga & _);exact(proj1 Ga))E7)as(G7 & D7 & B7 & C7 & _ & M7).
destruct(call_leaf _ _ _ _ _ L)as(Leaf & ->).
split.
2:{ split;[rewrite Leaf in Hc;destruct Hc as[<- _];discriminate|].
intros _.
refine(cold_step x5 x7(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)Q5 D7 B7 _ _ _).
- intros a Na;apply M7;intro Q;apply Na;auto.
- intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- intros a[-> | ->];left;[exact(ev_high 64 ltac:(lia))|exact(ev_high 184 ltac:(lia))]. }
refine(sinv_step x5 x7(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C7;exact(proj1(proj1 S5)))G7 D7 B7 _ _ _).
+ intros a Na;apply M7;intro Q;apply Na;auto.
+ intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+ intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
assert(S6:sinv x6 /\forwards h x6).
{ destruct(if_none _ _ _ _ _ E6)as[E|E].
- destruct(charge_call x5 x6 _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_ & _ & Ga & _);exact(proj1 Ga))E)as(G6 & D6 & B6 & C6 & _ & M6).
split.
2:{ intros ws item Start.
apply(cache_prefix_reads x6 ws item kb bs pl rows n bo arr tx log builder msg fence first).
refine(cache_prefix_frame x5 x6 ws item kb bs pl rows n bo arr tx log builder msg fence first
(P5 ws item Start) K88 KB Order G6 D6 B6 _).
intros a Low _ _;apply M6;pose proof(ev_high 64 ltac:(lia));pose proof(ev_high 184 ltac:(lia));intros ->;lia. }
refine(sinv_step x5 x6(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite C6;exact(proj1(proj1 S5)))G6 D6 B6 _ _ _).
+ intros a Na;apply M6;intro Q;apply Na;auto.
+ intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+ intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- destruct(seq_none _ _ _ _ E)as(m & Em & Ew).
destruct(charge_call x5 m _ ev ltac:(exact(proj1(proj1 S5)))ltac:(destruct S5 as(_ & _ & Ga & _);exact(proj1 Ga))Em)as(Gm & Dm & Bm & Cm & _ & Mm).
assert(Qm:cold m).
{ refine(cold_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)Q5 Dm Bm _ _ _).
- intros a Na;apply Mm;intro Q;apply Na;auto.
- intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)].
- intros a[-> | ->];left;[exact(ev_high 64 ltac:(lia))|exact(ev_high 184 ltac:(lia))]. }
assert(Sm:sinv m).
{
refine(sinv_step x5 m(fun a=>a=(ev+n2w 64)%w \/a=(ev+n2w 184)%w)S5 ltac:(rewrite Cm;exact(proj1(proj1 S5)))Gm Dm Bm _ _ _).
+ intros a Na;apply Mm;intro Q;apply Na;auto.
+ intros a Sa[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_introl Sa)ltac:(lia)ltac:(lia)Q)].
+ intros a La[Q|Q];[exact(ev_off a 64 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)|exact(ev_off a 184 ltac:(lia)(or_intror La)ltac:(lia)ltac:(lia)Q)]. }
destruct(wsk_sinv m x6 Sm Qm Ew)as(S & Forward).
split;[exact S|].
intros ws item Start;apply(Forward ws item).
refine(cache_prefix_frame x5 m ws item kb bs pl rows n bo arr tx log builder msg fence first
(P5 ws item Start) K88 KB Order Gm Dm Bm _).
intros a Low _ _;apply Mm;pose proof(ev_high 64 ltac:(lia));pose proof(ev_high 184 ltac:(lia));intros ->;lia. }
apply lreach_deccall_inv in L;destruct L as[[E0 ->]|(b8 & ls8 & rt8 & v8 & z8 & _ & _ & _ & _ & L)];[split;[exact(proj1 S6)|split;[intros _;exact(proj2 S6)|rewrite E0 in Hc;destruct Hc as[<- _];discriminate]]|].
exfalso;destruct Hg as[->| ->];refine(ncall_reach _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity.
Qed.
Theorem sload_calls_cached(y:state 64 F)(q:prog 64) g args:lreach(function_body guestFn_op_sload)h q y ->calls_here q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y /\(g=strlit "get_storage" ->forwards h y).
Proof.
intros L H G;destruct(sload_calls_with_cold y q g args L H G)as(S & C & _);exact(conj S C).
Qed.
Theorem sload_calls(y:state 64 F)(q:prog 64) g args:lreach(function_body guestFn_op_sload)h q y ->calls_here q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->sinv y.
Proof. intros L H G;exact(proj1(sload_calls_cached y q g args L H G)). Qed.
End Sload.
End Qz1d93.

Module Qz1d94.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qz5 Qze5 Qzf0a Qz1ad0 Qz113c Qzef9.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qzd6c Qz1a68 Qzefc Qzdb Qz170d Qz19a2 Qz843 Qzefa Qz162 Qzd6b Qz9fd Qz11a3.

Import Qz3 Qz1710 Qz16f5 Qz16f6 Qzf1e Qz9ec Qzdfe Qz6b7 Qz67b Qz4b Qzd63 Qz17 Qz100d Qz31f.
Import ListNotations.

Import Qz1d93.

Lemma linked_cold {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b:
linked_driver_memory s bs pl rows n bo arr tx log builder msg fence first ev a b ->
88<=w2n kb ->w2n kb+128<=w2n bs ->
Qz1d93.cold ev kb s.
Proof.
intros((hp & old & fresh & warm & Ptr & _ & Limit & _ & _ & _ & _ & _ & _ & _ & _ & _ & W & Group & _)
& (bound & R) & L) Lo Hi.
destruct(rollback_warm_members s hp bound ev msg old fresh warm a b _ W Group R L)as(-> & Ta & Tb).
assert(Clear:forall r,List.In r [a;b] ->apart_from(fun c l=>c=kb /\l=32)r).
{ intros r In base len c width [-> ->] Seg.
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold withdrawal_block_regions;right;right;right;right;right;split;reflexivity. }
pose proof(proj2(proj1 Group r (in_or_app _ _ _ (or_intror In))) _ _ _ _ Own Seg)as Apart.
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Apart;lia. }
exists hp,a,b;split.
- destruct R as(Pa & Pb & Wa & Wb & _ & _ & Rest);exact(conj Pa(conj Pb(conj Wa(conj Wb(conj Ta(conj Tb Rest)))))).
- split;[exact Limit|split;[exact(Clear a (or_introl eq_refl))|exact(Clear b (or_intror(or_introl eq_refl)))]].
Qed.

Theorem sload_site {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b q g args:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
lreach(function_body guestFn_op_sload)h q y ->calls_here q g args ->
g=strlit "warm_storage_key" \/g=strlit "get_storage" ->
sinv bs pl rows n bo arr tx log builder msg fence first ev y.
Proof.
intros M R Ev Fr Kb Lo Hi Sk Order.
pose proof(linked_cold h bs pl rows n bo arr tx log builder msg fence first ev kb a b R Lo Hi)as Ready.
exact(sload_calls h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 R)Ev Fr(proj2(proj2 R))
Kb Lo Hi Sk Order Ready y q g args).
Qed.
End Qz1d94.

Module Qz1d95.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1cbe Qz16f4 Qz100d Qz31f Qz945 Qz944 Qz45b Qz9ec Qz6b7 Qzdfe Qz1242 Qz7e Qz3 Qz17 Qzd6c Qz6b0 Qz5 Qzd57.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import Qz1cbf Qz1710 Qz8c Qz12b9 Qz3c.
Import ListNotations.


Import list.
Import Qz1cb1 Qz13d6 Qz13ce Qz390 Qz2a5 Qz46 Qze5 Qz1d7f Qz1d80 Qz1d7c Qz1017 Qz16f5 Qz1016 Qz1015 Qz1 Qza4 Qzdb.
Local Example transient_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_set_transient_storage))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma transient_frame_keys {F}(x z:state 64 F) args b ls rt r:
code x=guest_table ->Qz7e.entry_call x(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(r,z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C En Run k In.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)transient_globals k In)
(set_locals ls(dec_clock x)) z r C Run).
Qed.

Lemma high_metered {F}(e x z:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->metered_stack e x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
metered_stack e z ev rec.
Proof.
intros Fr Gap Meter Keys Words.
pose proof(proj1(proj1 Meter))as Live.
pose proof(executing_stack_floor x ev rec Live)as Low.
apply(metered_fields e x z ev rec Meter).
- exact(executing_stack_high_keys x z ev rec Fr Gap Keys (fun a H=>Words a(N.le_trans _ _ _ Low H))Live).
- intros i I;unfold gas_cell;apply Words.
destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct I as[->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma storage_key_around {F} fn(e x z:state 64 F) q args p ls rt r kb:
List.In fn key_handlers ->code e=guest_table ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
lreach(function_body fn) e q x ->calls_here q(strlit "u256_to_be32")args ->Qz7e.entry_call x(strlit "u256_to_be32")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->globals z=globals x /\unchanged_around_bytes x z(w2n kb)32.
Proof.
intros In C Kb Fit R Here En Run Flow.
assert(Cu:code x=guest_table)by exact(lreach_code _ _ _ _ C R).
assert(Du:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs & A & L & _);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(key_window fn e x q args kb In C Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY |++ ZIP(MAP fst [(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock x))=guest_table)by exact Cu.
assert(Quiet:evm_quiet_fn(strlit "u256_to_be32")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ Cu Quiet En Run Flow)as(rv & ->).
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Out:has_word entry output_key kb)by(unfold entry,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(u256_writes entry z kb rv Ce Out ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia) Run)as(Gl & W).
exact(conj Gl W).
Qed.
End Qz1d95.

Module Qz1d96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1cbe Qz16f4 Qz100d Qz31f Qz945 Qz944 Qz45b Qz9ec Qz6b7 Qzdfe Qz1242 Qz7e Qz3 Qz17 Qzd6c Qz6b0 Qz5 Qzd57.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import extra.
Import Qz1cbf Qz1710 Qz8c Qz12b9 Qz3c.
Import ListNotations.


Import Qz1cc0 Qz17e Qz4b Qz16e9 Qz1688 Qz464 Qz162 Qz2f9 Qz63 Qz2a0 Qz16db Qz101c Qz16ea Qz51.
Import lemmas.

Lemma transient_if {F}(e s t:state 64 F) g yes no ret:
lreach transient_body e(Seq(If g yes panLang.Skip)no)s ->
evaluate(Seq(If g yes panLang.Skip)no,s)=(Some(panSem.Return ret),t) ->
(lreach transient_body e yes s /\ evaluate(yes,s)=(Some(panSem.Return ret),t)) \/
(lreach transient_body e no s /\ evaluate(no,s)=(Some(panSem.Return ret),t)) \/
(exists u,evaluate(yes,s)=(None,u)).
Proof.
intros L Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(If g yes panLang.Skip,s))as[[r|]u]eqn:I in Run.
- injection Run as -> ->;left.
rewrite evaluate_eqn in I;cbn[evaluate_body]in I.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ L(l_seql _ _ _))(l_branch g yes panLang.Skip s w G))as Ly.
destruct(negb _)in I,Ly;[auto|rewrite evaluate_eqn in I;discriminate].
- right;pose proof(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ I))as Ln.
rewrite evaluate_eqn in I;cbn[evaluate_body]in I.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate.
destruct(negb _)in I;[right;now exists u|rewrite evaluate_eqn in I;injection I as <-;auto].
Qed.

Theorem transient_high {F}(e t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ret:
mapped e ->runtime_message_tables e bs pl rows n bo arr tx log builder msg fence first ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals e)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
sok(params(strlit "set_transient_storage"))e ->
evaluate(transient_body,e)=(Some(panSem.Return ret),t) ->
forall a,scratchStart<=w2n a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run a High.
pose proof(transient_journal_tail e bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & _ & Hi & _ & TxF & FM & MF & FH & _).
assert(Fit:w2n(block_key_address bs)+52<=scratchStart)by
(destruct Order;change scratchStart with 2952790016;rewrite limit_val in Hi;lia).
cbn[transient_body function_body guestFn_set_transient_storage body]in Run.
destruct(lexical_binding_return transient_body e e t _ _ _ _ _ ret (lr0 _ _) Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qz1688.lookup_body e _ _ _ _ _ _ _ _ C En1 sk_lookup)as ->.
destruct(storage_key_range(set_locals ls1(dec_clock e))z1(block_key_address bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia) Run1)as(G1 & W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(lreach_code _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(arithmetic_reader_sound 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(or_intror (N.le_trans _ _ _ Fit High))). }
rewrite <-Same.
destruct(transient_if _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- exact(Tail x2 t2 _ _ ret (lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey a High).
- pose proof(lreach_code _ _ _ _ C Ln)as C2.
destruct(lexical_binding_return _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(heap_alloc_return (set_locals ls4(dec_clock x2)) z4 (n2w 32) v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & _).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(heap_ptr_at e p0)in Pp;unfold heap_ptr_at in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(returning_sequence (panLang.Store (Var Local(strlit "v")) (Var Local(strlit "value"))) _ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
rewrite(Tail _ _ _ _ _ (lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl) Rest a High).
destruct(store_eval_frame _ _ _ _ E5)as(_ & _ & _ & Writes).
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite setv_here in D.
injection D as <-;injection E as <-;apply misses_below.
change(w2n h+8*4<=w2n a);rewrite limit_val in Lim;change scratchStart with 2952790016 in High;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qz1d96.

Module Qz1d97.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1cbe Qz16f4 Qz100d Qz31f Qz945 Qz944 Qz45b Qz9ec Qz6b7 Qzdfe Qz1242 Qz7e Qz3 Qz17 Qzd6c Qz6b0 Qz5 Qzd57.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1d96 Qz16f5 Qze5 Qz1688 Qz13ac.

Theorem tstore_site_high {F}(h y t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
lreach(function_body guestFn_op_tstore)h p y ->calls_here p(strlit "set_transient_storage")args ->
Qz7e.entry_call y(strlit "set_transient_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(r,t) ->finish_or_error r ->
forall a,scratchStart<=w2n a ->memory t a=memory y a.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow.
destruct(tstore_transient_entry h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt
M Rh Ev Fr Kb Fit L Here En)as(Rq & Mc & Gc).
pose proof(lreach_code _ _ _ _ (proj1 M)L)as C.
assert(Quiet:evm_quiet_fn(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret & ->).
pose proof(Qz13ac.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En st_lookup)as ->.
exact(transient_high _ t bs pl rows n bo arr tx log builder msg fence first ret
Mc (rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq) Before After
ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk) Order So Run).
Qed.
End Qz1d97.

Module Qz1d98.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qz1cbe Qz16f4 Qz100d Qz31f Qz945 Qz944 Qz45b Qz9ec Qz6b7 Qzdfe Qz1242 Qz7e Qz3 Qz17 Qzd6c Qz6b0 Qz5 Qzd57.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.


Import Qz1d96 Qz16f5 Qze5 Qz1688 Qz13ac.


Import Qz1d95 Qz1d97 Qz1d7f Qz1d80 Qz1d7c Qz466 Qz1233 Qz1ba1 Qz464 Qz1bdc Qz1017 Qz51 Qz45f.

Import Qz1be5 Qz1403 Qz13d2 Qz13d6 Qzed7 Qz46 Qz1cb1.

Lemma high_bank_meter {F}(h x z:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
bank_words h x ev rec /\metered_stack h x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->
bank_words h z ev rec /\metered_stack h z ev rec.
Proof.
intros Fr Gap ((Live & Obs) & Meter) Keys Words.
pose proof(high_metered h x z ev rec Fr Gap Meter Keys Words)as End.
split;[split;[exact(proj1(proj1 End))|]|exact End].
intros a A;rewrite Words;[exact(Obs a A)|].
pose proof(executing_stack_floor x ev rec Live)as Floor.
destruct A as[[(off & Small & ->)|Hi] _];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Definition tstore_allowed f:=metered_call f || arithmetic_reader 8 f ||
bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "set_transient_storage").
Example tstore_checked:invariant_check neutral_statement tstore_allowed(function_body guestFn_op_tstore)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem tstore_metered {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb r:
mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(tstore_side ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
FLOOKUP(globals h)sk_key=Some(ValWord(block_key_address bs)) ->storage_key_order bs tx ->
aligned_stack h ev rec ->evaluate(function_body guestFn_op_tstore,h)=(r,t) ->finish_or_error r ->
bank_words h t ev rec /\metered_stack h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(checked_lexical_exit (function_body guestFn_op_tstore) h (fun x=>bank_words h x ev rec /\metered_stack h x ev rec)
(fun x y H _ _ W=>conj(bank_words_data h x y ev rec H(proj1 W))(metered_data h x y ev rec H(proj2 W))) tstore_allowed _ M tstore_checked r t
(conj (conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _))) Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold tstore_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Bank & Meter) En Body Flow.
exact(conj(banked_stack_invocation _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow)
(metered_writer _ h ev rec M Fr Gap site f args Types Here x b ls rt o z At Meter En Body Flow)).
- intros x b ls rt o z At W (vs & A & L & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in L.
pose proof(arithmetic_reader_sound 8 f Ch vs b ls rt L(set_locals ls(dec_clock x)) z o C Body)as D.
exact(conj(bank_words_data h x z ev rec D(proj1 W))(metered_data h x z ev rec D(proj2 W))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(storage_key_around guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(high_bank_meter h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(high_bank_meter h x z ev rec Fr Gap W).
+ exact(transient_frame_keys x z args b ls rt o (lreach_code _ _ _ _ (proj1 M) At) En Body).
+ assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(tstore_site_high h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End Qz1d98.

Module Qz1d99.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qzed7 Qz464 Qz1d80 Qz1d7f Qz1d7c Qz1d86 Qz1d94 Qz1cc1 Qz1d87 Qz1cc2 Qz1d95 Qz1d98 Qz1be5 Qz1ba1 Qzdb Qz3 Qz2f5 Qz2a5 Qz1403 Qz13d6 Qz16f6 Qz1a9d Qz1710 Qz46 Qze5 Qz1cb1 Qz1688 Qz45b Qz1017 Qzf1e Qz17 Qzdfe Qz1bdc Qz944 Qz390 Qz945 Qz31f Qz7e Qz466 Qz1233 Qz5 Qz100d Qz9ec Qz6b7 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(checked_keys k))(function_body guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma record_bank_meter {F}(h x z:state 64 F) ev rec:
frame_record ev ->w2n rec+104<=w2n ev ->
bank_words h x ev rec /\metered_stack h x ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall a,w2n rec<=w2n a ->memory z a=memory x a) ->
bank_words h z ev rec /\metered_stack h z ev rec.
Proof.
intros Fr Gap ((Live & Obs) & Meter) Keys Words.
pose proof(executing_stack_high_keys x z ev rec Fr Gap Keys Words Live)as End.
split.
- split;[exact End|].
intros a A;rewrite Words;[exact(Obs a A)|].
destruct A as[[(off & Small & ->)|Hi] _];[rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia)|];lia.
- apply(metered_fields h x z ev rec Meter End).
intros i I;unfold gas_cell;apply Words.
destruct Fr as(Lo & Hi & _);change(w2n ev+280<=2965299200)in Hi.
destruct I as[->|[->| ->]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition sload_allowed f:=metered_call f || arithmetic_reader 8 f ||
bool_decide(f=strlit "u256_to_be32") || bool_decide(f=strlit "is_warm_storage_key" \/f=strlit "warm_storage_key" \/f=strlit "get_storage").
Example sload_checked:invariant_check neutral_statement sload_allowed(function_body guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example read_globals:
List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||
(List.forallb(Qz2f5.entry_ok k gs_allow)(functions guestAst) &&
Qz2f5.keeps_key k gs_allow read_storage_body))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma read_frame_keys {F}(x z:state 64 F) r:
code x=guest_table ->evaluate(read_storage_body,x)=(r,z) ->
FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr") ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run Scratch k In.
pose proof(proj1(List.forallb_forall _ _)read_globals k In)as G.
apply orb_true_iff in G as[G|G].
- apply bool_decide_spec in G;now subst k.
- apply andb_true_iff in G as[A B].
exact(Qz2f5.run_keeps_key k gs_allow A(read_storage_body,x)C B r z Run).
Qed.
Local Lemma storage_lookup_body:FLOOKUP guest_table(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Definition read_site_frames {F}(h:state 64 F)(rec:word 64) bs pl rows n bo arr tx log builder msg fence first ev:=
forall site x args b ls rt z v,
lreach(function_body guestFn_op_sload)h site x ->calls_here site(strlit "get_storage")args ->
Qz7e.entry_call x(strlit "get_storage")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
sinv bs pl rows n bo arr tx log builder msg fence first ev x ->
bank_words h x ev rec ->
world_read_frame(set_locals ls(dec_clock x))(w2n rec).

Theorem sload_metered_sites {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
aligned_stack h ev rec ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
bank_words h t ev rec /\metered_stack h t ev rec /\
(forall q x,lreach(function_body guestFn_op_sload)h q x ->bank_words h x ev rec).
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
pose proof(All _ _ (reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
change(w2n heap_limit)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(block_key_address bs)+52<=scratchStart)by(destruct Order;lia).
set(P:=fun x=>bank_words h x ev rec /\metered_stack h x ev rec).
assert(Move:forall x y,Qz51.memory_globals y=Qz51.memory_globals x ->P x ->P y).
{ intros x y H W;exact(conj(bank_words_data h x y ev rec H(proj1 W))(metered_data h x y ev rec H(proj2 W))). }
assert(Init:P h)by(exact(conj (conj(proj1 Live)(fun _ _=>eq_refl))(conj Live(N.le_refl _)))).
assert(Calls:forall site f args,sload_allowed f=true ->calls_here site f args ->
preserves_lexical_invocation (function_body guestFn_op_sload) h P site f args).
2:{ assert(End:P t).
{ refine(checked_lexical_exit (function_body guestFn_op_sload) h P
(fun x y H _ _=>Move x y H) sload_allowed Calls M sload_checked r t Init Run _).
destruct r;exact Good || contradiction. }
split;[exact(proj1 End)|split;[exact(proj2 End)|]].
intros q x L;exact(proj1(reflected_lexical_invariant _ h P Move (proj1 M) sload_allowed Calls q x sload_checked Init L)). }
intros site f args Ch Here.
unfold sload_allowed in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:neutral_stack_call f=true \/f=strlit "charge_gas").
{ unfold metered_call in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:stack_effect f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply lexical_invocation_from_reached;intros x b ls rt o z At (Bank & Meter) En Body Flow.
exact(conj(banked_stack_invocation _ h h ev rec site f args M Fr Gap Stack Here x b ls rt o z At Bank En Body Flow)
(metered_writer _ h ev rec M Fr Gap site f args Types Here x b ls rt o z At Meter En Body Flow)).
- intros x b ls rt o z At W (vs & A & L & _) Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C;rewrite C in L.
pose proof(arithmetic_reader_sound 8 f Ch vs b ls rt L(set_locals ls(dec_clock x)) z o C Body)as D.
exact(conj(bank_words_data h x z ev rec D(proj1 W))(metered_data h x z ev rec D(proj2 W))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(storage_key_around guestFn_op_sload h x z site args b ls rt o kb
ltac:(unfold key_handlers;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
apply(high_bank_meter h x z ev rec Fr Gap W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(lreach_code _ _ _ _ (proj1 M) At)as C.
assert(Quiet:evm_quiet_fn f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v & ->).
destruct Ch as[->|Writers].
+ pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En iwsk_lookup)as ->.
pose proof(All _ _ (lreach_reached _ _ _ _ At))as K.
destruct(iwsk_frame(set_locals ls(dec_clock x))z v(block_key_address bs)C K
ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia) Body)
as(G & _ & _ & _ & Words & _).
apply(high_bank_meter h x z ev rec Fr Gap W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))).
+ destruct(sload_site h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args
M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx & R & (E & K) & Links).
pose proof(rt_same x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
* pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En wsk2_lookup)as ->.
apply(high_bank_meter h x z ev rec Fr Gap W).
-- intros k In;exact(full_globals_sound k _ (@checked_keys_sound F k) _ (proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x)) z _ C Body).
-- exact(warm_storage_high (set_locals ls(dec_clock x)) z ev bs pl rows n bo arr tx log builder msg fence first v
Mx R' E Fr Links K Order Body).
* pose proof(Frames site x args b ls rt z v At Here En Body
(conj Mx(conj R(conj(conj E K)Links)))(proj1 W))as H.
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base & cap & top & _ & _ & Ptr & _).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(storage_returns_scratch (set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(record_bank_meter h x z ev rec Fr Gap W).
-- exact(read_frame_keys (set_locals ls(dec_clock x)) z _ C Body Scratch).
-- exact(storage_read_high (set_locals ls(dec_clock x)) z bs pl rows n bo arr tx log builder msg fence first (w2n rec) v
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W)))
(read_frames_from_world (set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first (w2n rec)
Mx R' K Order (executing_stack_floor x ev rec(proj1(proj1 W))) H) Body).
Qed.

Theorem sload_metered {F}(h t:state 64 F) bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r:
mapped h ->linked_driver_memory h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->frame_record ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->
(forall p u,reached(function_body guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(block_key_address bs))) ->
storage_key_order bs tx ->
read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev ->
aligned_stack h ev rec ->evaluate(function_body guestFn_op_sload,h)=(r,t) ->finish_or_error r ->
bank_words h t ev rec /\metered_stack h t ev rec.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good.
destruct(sload_metered_sites h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r
M Rh Ev Fr Gap Kb Lo Hi All Order Frames Live Run Good)as(Bank & Meter & _).
exact(conj Bank Meter).
Qed.
End Qz1d99.

Module Qz1d9a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa.

Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz177a Qz177e Qz177d Qz1733 Qz177c Qz1714 Qz9fd Qz67b Qz11fa Qzdea Qzefd Qze1d Qze55 Qz15f0 Qz16f4 Qzd6c Qz260 Qzd57 Qz17 Qzf76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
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
Import Qz123d Qz17bc Qz177b Qz464 Qzdff Qze00 Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz1009 Qz19d ProtectedGlobal Qz16f4.
Import Qz16f6 Qz12c7 Qz17ba Qz17bb.
Import Qz1733 Qz177c Qz177d Qz1a3.
Import Qz17be.
Import Qz1a94 Qz1a95 Qz17bd Qzfd4 Qzef5 Qz466 Qz45 Qz4f7 Qz4f6 Qza1 Qz4b Qz16db Qz460 Qz45f Qz8c Qz944.
Import combin.
Local Opaque guest_table guestAst evaluate.
(* A memory frame relative to a snapshot m0 on the protected words Fp, with the heap pointer kept in [h0, heap_limit]. *)
Definition mq {F}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(x:state 64 F):Prop:=
(forall a,Fp a->memory x a=m0 a) /\exists h,heap_ptr_at x h /\aligned 3 h /\w2n h0<=w2n h<=w2n heap_limit.
(* Leaves without children whose effect on the frame is checked here (stores need placement). *)
Definition mq_leaf(p:prog 64):bool:=match p with
|Assign Global k _=>negb(bool_decide(k=strlit "heap_ptr"))
|panLang.Store _ _=>true|StoreByte _ _=>true|panLang.Return _=>true|Raise _ _=>true|_=>false end.








(* Catch handlers that never finish normally: an mpt_fail call, or a statement call followed by a re-raise. *)




Lemma standalone_no_return {F}(x z:state 64 F) g a v:evaluate(panLang.Call(Some(None,None))g a,x)<>(Some(panSem.Return v),z).
Proof. intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;try discriminate E. Qed.




Section MF.
Context {F:Type}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(root:prog 64)(start:state 64 F).
Let Q:=mq(F:=F)Fp m0 h0.
Hypothesis Ms:mapped start.


(* Placement of the stores reached in this activation. *)
Hypothesis SP:forall de dv x dst v,reached root start(panLang.Store de dv)x ->Q x ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->
forall y,Fp y ->misses_words y dst(flatten v).
Hypothesis BP:forall de dv x dst,reached root start(StoreByte de dv)x ->Q x ->eval x de=Some(ValWord dst) ->forall y,Fp y ->byte_align dst<>y.


Theorem mq_alloc site args:preserves_invocation root start Q site(strlit "alloc")args.
Proof.
intros s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct create_facts as(Qa & _ & Dal).
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- pose proof En as(vs & Args & Lk & _).
unfold lookup_code in Lk;rewrite(proj1 M),Dal in Lk;match type of Lk with context[if ?c then _ else _]=>destruct c eqn:Lc end;[injection Lk as <- <- _|discriminate Lk].
apply andb_true_iff in Lc as(_ & Lr);apply bool_decide_spec in Lr.
inversion Lr as[|x y l1 l2 Sh Rest];subst;inversion Rest;subst.
destruct y as[[w]| |];cbn in Sh;try discriminate Sh.
set(e:=set_locals(FEMPTY |++ ZIP(MAP fst[(strlit "n",One)],[ValWord w]))(dec_clock s))in Run.
assert(Hn:has_word e(strlit "n")w)by(unfold e,has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(heap_alloc_return e t w v(proj1 M)Hn Run)as(hp & Hp & Room & Upper & _ & Mt & Gt).
destruct Live as(K & h & H & A & B).
assert(Ee:FLOOKUP(globals e)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by reflexivity.
rewrite Ee in Hp;change(heap_ptr_at s hp)in Hp;pose proof(heap_fold s h hp H Hp)as ->.
split;[intros a Fa;rewrite Mt;exact(K a Fa)|exists(heap_next h w);split;[|split;[unfold heap_next;apply aligned_align|pose proof(Room(proj2 B));split;[lia|exact Upper]]]].
unfold heap_ptr_at;rewrite Gt,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)].
- subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock s))(proj1 M)(quiet_callee s _ args _ ls rt(proj1 M)En Qa)_ _ Run exn eq_refl).
Qed.
Theorem mq_trap site args:preserves_invocation root start Q site(strlit "trap_with")args.
Proof.
intros s p ls rt r t At Live En Run Fin.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof(ep_entry_body s _ args p ls rt(proj1 M)En)as Eb.
assert(Bd:ep_bodyof(strlit "trap_with")=function_body guestFn_trap_with)by(vm_compute;reflexivity).
rewrite Bd in Eb;subst p.
destruct r as[[| | | |v|tag exn|evt]|];cbn in Fin;try contradiction.
- exfalso;exact(trap_excludes_return _ _ _ Run).
- subst tag;exfalso;exact(trap_excludes_evm(set_locals ls(dec_clock s))t exn(proj1 M)Run).
Qed.
Hypothesis RelP:forall site a x p ls rt,reached root start site x ->calls_here site(strlit "heap_release")a ->Q x ->
Qz7e.entry_call x(strlit "heap_release")a p ls rt ->
forall w,has_word(set_locals ls(dec_clock x))(strlit "m")w ->aligned 3 w /\w2n h0<=w2n w<=w2n heap_limit.


(* A handled call whose handler cannot finish normally behaves like a plain call. *)




(* Closure over a call family: every function whose body passes checked2 with mq_leaf, given the boundary functions. *)




(* One stage: a function whose body passes the check with aborting handled calls into the family. *)


End MF.
End Qz1d9a.

Module Qz1d9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa.

Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz177a Qz177e Qz177d Qz1733 Qz177c Qz1714 Qz9fd Qz67b Qz11fa Qzdea Qzefd Qze1d Qze55 Qz15f0 Qz16f4 Qzd6c Qz260 Qzd57 Qz17 Qzf76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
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
Import Qz123d Qz17bc Qz177b Qz464 Qzdff Qze00 Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz1009 Qz19d ProtectedGlobal Qz16f4.
Import Qz16f6 Qz12c7 Qz17ba Qz17bb.
Import Qz1733 Qz177c Qz177d Qz1a3.
Import Qz17be.
Import Qz1a94 Qz1a95 Qz17bd Qzfd4 Qzef5 Qz466 Qz45 Qz4f7 Qz4f6 Qza1 Qz4b Qz16db Qz460 Qz45f Qz8c Qz944.
Import Qz1d9a Qz12cf Qz2a0 Qzfb8.
Import combin.
Local Opaque guest_table guestAst evaluate.
Definition leaf_shape:prog 64:=DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]
(Seq(panLang.Call(Some(None,None))(strlit "keccak256")[Var Local(strlit "addr");Const(n2w 20);Var Local(strlit "h")])
(DecCall(strlit "r")(Comb[One;One;One])(strlit "trie_lookup")[panLang.Load One(Op asm.Add[Var Global(strlit "ws");Const(n2w 24)]);Var Local(strlit "h")]
(Seq(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])(panLang.Return(Var Local(strlit "r"))))))).
Definition wsB0:=gallow["alloc";"trap_with"].
Example leaf_facts:ep_bodyof(strlit "ws_account_leaf")=leaf_shape /\ep_bodyof(strlit "heap_mark")=panLang.Return(Var Global(strlit "heap_ptr")) /\
ep_bodyof(strlit "heap_release")=function_body guestFn_heap_release /\
FLOOKUP guest_table(strlit "heap_release")=Some([(strlit "m",One)],(function_body guestFn_heap_release,One)) /\
evm_quiet_fn(strlit "ws_account_leaf")=true /\
writes_or_reads(effect_function2 mq_leaf wsB0 6)(strlit "keccak256")=true /\writes_or_reads(effect_function2 mq_leaf wsB0 6)(strlit "trie_lookup")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof effect_function2.
(* heap_release(mark) with an in-range mark keeps the frame. *)


Lemma mark_run {F}(x z:state 64 F) b ls rt v:code x=guest_table ->Qz7e.entry_call x(strlit "heap_mark")[]b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->
FLOOKUP(globals x)(strlit "heap_ptr")=Some v /\memory_globals z=memory_globals x.
Proof.
intros C En Run;destruct leaf_facts as(_ & Bm & _).
pose proof(ep_entry_body x _ _ b ls rt C En)as Eb;rewrite Bm in Eb;subst b.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval lookup_kvar]in Run.
destruct(FLOOKUP(globals _)_)as[g|]eqn:G in Run;[|discriminate Run].
destruct(_<=?_)in Run;[injection Run as -> <-|discriminate Run].
split;[exact G|reflexivity].
Qed.
Section Leaf.
Context {F:Type}(Fp:word 64->Prop)(m0:word 64->word_lab 64)(h0:word 64)(root:prog 64)(start:state 64 F).
Let Q:=mq(F:=F)Fp m0 h0.
Hypothesis Ms:mapped start.
Hypothesis SP:forall de dv x dst v,reached root start(panLang.Store de dv)x ->Q x ->eval x de=Some(ValWord dst) ->eval x dv=Some v ->
forall y,Fp y ->misses_words y dst(flatten v).
Hypothesis BP:forall de dv x dst,reached root start(StoreByte de dv)x ->Q x ->eval x de=Some(ValWord dst) ->forall y,Fp y ->byte_align dst<>y.
Lemma W0 site f args:wsB0 f=true ->calls_here site f args ->preserves_invocation root start Q site f args.
Proof.
intros Bf Hc;unfold wsB0,gallow in Bf;simpl in Bf.
repeat(apply orb_true_iff in Bf as[Bf|Bf];[apply bool_decide_spec in Bf;subst f|]);try discriminate Bf.
- exact(mq_alloc Fp m0 h0 root start Ms site args).
- exact(mq_trap Fp m0 h0 root start Ms site args).
Qed.
(* ws_account_leaf restores the heap to its own mark, which the frame keeps in [h0, heap_limit]. *)


End Leaf.
End Qz1d9b.

Module Qz1d9c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa.

Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz177a Qz177e Qz177d Qz1733 Qz177c Qz1714 Qz9fd Qz67b Qz11fa Qzdea Qzefd Qze1d Qze55 Qz15f0 Qz16f4 Qzd6c Qz260 Qzd57 Qz17 Qzf76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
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
Import Qz123d Qz17bc Qz177b Qz464 Qzdff Qze00 Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz1009 Qz19d ProtectedGlobal Qz16f4.
Import Qz16f6 Qz12c7 Qz17ba Qz17bb.
Import Qz1733 Qz177c Qz177d Qz1a3.
Import Qz17be.
Import Qz1a94 Qz1a95 Qz17bd Qzfd4 Qzef5 Qz466 Qz45 Qz4f7 Qz4f6 Qza1 Qz4b Qz460 Qz45f Qz8c Qz944.
Import Qz1d9a Qz12 Qz12cf Qz2a0 Qz16db Qz15f0 Qz1612.
Local Opaque guest_table guestAst evaluate.
(* Every witness-footprint cell lies below the heap pointer. *)
Lemma wit_below {F}(s:state 64 F) bs pl rows n bo arr tx floor log kbuf address builder msg fence first hp a:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
rollback_live s bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->heap_ptr_at s hp ->
wit_footprint s bs pl rows n bo arr tx log builder msg fence first kbuf a ->w2n a+8<=w2n hp.
Proof.
intros Before After Live H Fp.
pose proof Live as(rn & prior & L & N & Cap & D & Tg & R & O & E & Cv).
pose proof R as(hq & old & fresh & warm & Lay).
pose proof Lay as(Hq & Al & Lim & BsTx & TxF & FM & MF & FH & _).
pose proof(heap_fold s hp hq H Hq)as Eq;subst hq.
destruct Fp as[C|[C|[C|[C|(r & b & len & Lr & Sg & C)]]]];[unfold contained_word in C;lia..|].
unfold contained_word in C.
destruct Lr as[(hp' & o' & f' & w' & L' & Lay' & Ie & I)|[(hp' & off & H' & Io & Gc & Tr)|(hp' & outer & rws & Dir & Ir)]].
- pose proof Lay' as(H'' & _);pose proof(heap_fold s hp hp' H H'')as Eq;subst hp'.
destruct(Ie hp o' f' w' Lay')as(Gr' & _).
destruct(proj1(proj1 Gr' r I))as(Bq & Wq & Wide & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Bq Wide b len Sg)as(_ & _ & B3);lia.
- pose proof(heap_fold s hp hp' H H')as Eq;subst hp'.
pose proof(row_segments_below s hp r b len Tr Sg);lia.
- pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(heap_fold s hp hp' H H0)as Eq;subst hp'.
destruct Sd as(TrO & _ & Rows & _).
destruct Ir as[->|I];[pose proof(row_segments_below s hp outer b len TrO Sg);lia|].
pose proof(row_segments_below s hp r b len(proj1(Rows r I))Sg);lia.
Qed.
(* A successful word store into ordinary memory at or above dst leaves every word below dst untouched. *)
Lemma stores_above ws:forall(dst:word 64) m m' y,mem_stores dst ws ordinaryDomain m=Some m' ->w2n y+8<=w2n dst ->misses_words y dst ws.
Proof.
induction ws as[|w ws IH];intros dst m m' y E Ab;cbn[mem_stores misses_words]in *;[exact Logic.I|].
unfold mem_store in E;destruct(classical_dec _)as[Dd|];[|discriminate E].
destruct(ordinary_cell dst Dd)as(Lo & Hi);change heapEnd with 33806089704 in Hi.
split;[intro Eq;subst y;lia|].
apply(IH _ _ _ y E).
assert(W:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64).
rewrite<-(n2w_w2n dst)at 1;rewrite word_add_n2w,w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
rewrite W;lia.
Qed.
Lemma store_above_frame {F}(x z:state 64 F) de dv:evaluate(panLang.Store de dv,x)=(None,z) ->memaddrs x=ordinaryDomain ->
locals z=locals x /\globals z=globals x /\memaddrs z=memaddrs x /\be z=be x /\
forall y,(forall dst,eval x de=Some(ValWord dst) ->w2n y+8<=w2n dst) ->memory z y=memory x y.
Proof.
intros E Dm;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x de)as[vv|]eqn:De;[|discriminate E];destruct vv as[wl| |];try discriminate E;destruct wl as[dst].
destruct(eval x dv)as[v|]eqn:Dv;[|discriminate E].
destruct(mem_stores _ _ _ _)as[m|]eqn:Ms;[|discriminate E];injection E as <-.
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
intros y Ab;cbn[set_memory memory].
rewrite Dm in Ms;exact(misses_words_sound y dst _ _ _ _(stores_above _ dst _ _ y Ms(Ab dst eq_refl))Ms).
Qed.




Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.


(* acct_new keeps rollback_live outright: its four stores land in the block it has just allocated above the footprint. *)
End Qz1d9c.

Module Qz1d9d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa.

Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz177a Qz177e Qz177d Qz1733 Qz177c Qz1714 Qz9fd Qz67b Qz11fa Qzdea Qzefd Qze1d Qze55 Qz15f0 Qz16f4 Qzd6c Qz260 Qzd57 Qz17 Qzf76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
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
Import Qz123d Qz17bc Qz177b Qz464 Qzdff Qze00 Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz1009 Qz19d ProtectedGlobal Qz16f4.
Import Qz16f6 Qz12c7 Qz17ba Qz17bb.
Import Qz1733 Qz177c Qz177d Qz1a3.
Import Qz17be.
Import Qz1a94 Qz1a95 Qz17bd Qzfd4 Qzef5 Qz466 Qz45 Qz4f7 Qz4f6 Qza1 Qz4b Qz16db Qz460 Qz45f Qz8c Qz944.
Import Qz1d9a Qz1d9b.
Local Opaque guest_table guestAst evaluate.












Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof effect_function2.
Section Ws.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* Placement inside the witness account read entered at e (heap pointer hp): stores and byte stores miss the witness footprint of e. *)




End Ws.
Section Upgrade.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* get_account's caller conditions with the witness account read reduced to its placement facts. *)






(* get_account with the witness account read verified: remaining conditions are the htab_set row facts and store placements. *)


End Upgrade.
End Qz1d9d.

Module Qz1d9e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8 Qz1680.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16db Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3 Qz16e4 Qz16e5.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qz93e Qz100d Qz101c Qzff5.
Import Qz186 Qz184 Qz9f8 Qz15e Qz181 Qz17c Qz162 Qz183 Qz17f Qz170 Qz157 Qz15c Qzdb.
Import Qz5f7 Qz5ed Qz2a5 Qz2f4 Qz2b8 Qz942.
Import Classical.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

(* Read-only calls of the setter prefix: htab_find_leaf, memeq, htab_first_diff. *)
Import Qz16ef Qz16e9.
Import Qz5 Qz17 Qz100d Qz7e Qz31f Qz1 Qzd6c Qzdd7 Qzdd9 Qzdd6 Qzd57 Qz4b Qz63 Qz3fa Qza4 Qz7 Qz93 Qz17e Qz196 Qz464 Qz51 Qz16f0 Qzddf Qz1684 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz16ea Qz46 Qz45.
Import alignment.

Import Qz11fa Qz400 Qz401 Qz3fc Qz39b Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz8c Qz7f Qz1a4 Qza4 Qz464.
Import Qz16ef Qz16ee Qz6b5 Qz16f3.
Import Qz16f8 Qz1704 Qz16ff Qz16f5 Qz16f7 Qzf0a Qz843 Qzd6b Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qz16f1 Qz5 Qz16f6 Qzded Qz889 Qz6b0 Qzd62 Qzdfe Qz6b7 Qzd57.
Open Scope N_scope.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qz46 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz100d Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0 Qz50.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa.

Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz15b9 Qz1604 Qz15c4 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7 Qz51.
Import Qz1720 Qzdee Qze15 Qzdeb Qz39b.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz177a Qz177e Qz177d Qz1733 Qz177c Qz1714 Qz9fd Qz67b Qz11fa Qzdea Qzefd Qze1d Qze55 Qz15f0 Qz16f4 Qzd6c Qz260 Qzd57 Qz17 Qzf76.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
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
Import Qz123d Qz17bc Qz177b Qz464 Qzdff Qze00 Qz461 Qz45b Qz17 Qz2b7 Qz260 Qzd57 Qzde9 Qz1009 Qz19d ProtectedGlobal Qz16f4.
Import Qz16f6 Qz12c7 Qz17ba Qz17bb.
Import Qz1733 Qz177c Qz177d Qz1a3.
Import Qz17be.
Import Qz1a94 Qz1a95 Qz17bd Qzfd4 Qzef5 Qz466 Qz45 Qz4f7 Qz4f6 Qza1 Qz4b Qz16db Qz460 Qz45f Qz8c Qz944.
Import Qz1d9a Qz12cf Qz2a0 Qzfb8.
Import combin.
Import Qz1d9b Qz1d9c Qz6a2 Qz3fc Qz3fa Qza4 Qz1250 Qz196b.
Local Opaque guest_table guestAst evaluate.
Definition nib_args:list(exp 64):=[Var Local(strlit "key_hash32");Const(n2w 32);Var Global(strlit "mpt_nib_scratch")].
Definition walk_call:prog 64:=TailCall(strlit "trie_walk")[Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");Const(n2w 64)].
Example lookup_facts:ep_bodyof(strlit "trie_lookup")=Seq(panLang.Call(Some(None,None))(strlit "key_to_nibbles")nib_args)walk_call /\
FLOOKUP guest_table(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_key_to_nibbles,One)) /\
arithmetic_reader 8(strlit "trie_walk")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check ep_bodyof.
(* trie_lookup only writes the 64 nibble bytes at mpt_nib_scratch. *)
Lemma trie_lookup_frame {F}(s t:state 64 F) ret dst:code s=guest_table ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord dst) ->
w2n dst+64<=w2n heap_limit ->
evaluate(Seq(panLang.Call(Some(None,None))(strlit "key_to_nibbles")nib_args)walk_call,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall a,w2n dst+64<=w2n a ->memory t a=memory s a.
Proof.
intros C G Lim Run;destruct lookup_facts as(_ & Dk & Rw).
pose proof(fun Hf=>returning_sequence _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Fill & Walk).
destruct(call_none _ _ _ _ Fill)as(body & ls & rt & value & mid & Enter & Body & ->).
destruct(checked_scalar_call_argument s(strlit "key_to_nibbles")nib_args body ls rt _ _ _ 2%nat(strlit "out")(Var Global(strlit "mpt_nib_scratch"))C Enter Dk eq_refl eq_refl)
as(d & -> & Addr & Dst).
cbn[eval]in Addr;rewrite G in Addr;injection Addr as <-.
destruct(checked_scalar_call_argument s(strlit "key_to_nibbles")nib_args _ ls rt _ _ _ 1%nat(strlit "n")(Const(n2w 32))C Enter Dk eq_refl eq_refl)
as(nn & _ & [= <-] & Len).
assert(Room:w2n dst+64<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
destruct(nibble_output_range _ mid dst(n2w 32)value Dst Len ltac:(vm_compute;reflexivity)ltac:(change(w2n dst+64<=dimword 64);exact Room)Body)
as(Globals & Outside).
assert(Cu:code(set_locals(locals s)mid)=guest_table).
{ pose proof(evaluate_code_invariant _ _ _ _ Body)as Cm;cbn[set_locals code]in Cm|-*;exact(eq_trans Cm C). }
unfold walk_call in Walk;rewrite evaluate_eqn in Walk;cbn[evaluate_body]in Walk.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Walk;[|discriminate Walk].
destruct(lookup_code _ _ _)as[[b[ls2 rt2]]|]eqn:Lk in Walk;[|discriminate Walk].
destruct(clock _=?0)eqn:Tick in Walk;[discriminate Walk|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Walk.
assert(En2:Qz7e.entry_call(set_locals(locals s)mid)(strlit "trie_walk")[Var Local(strlit "root");Var Global(strlit "mpt_nib_scratch");Const(n2w 64)]b ls2 rt2)
by(exists vs;auto).
destruct(evaluate(b,set_locals ls2(dec_clock(set_locals(locals s)mid))))as[[r|]z]eqn:E in Walk;[destruct r|];try discriminate Walk.
destruct(negb _)in Walk;[discriminate Walk|].
injection Walk as _ <-.
destruct(reader_entry _ z _ _ b ls2 rt2 _ Cu Rw En2 E)as(Mz & Gz & _).
cbn[empty_locals set_locals memory globals]in Mz,Gz|-*.
split;[rewrite Gz;exact Globals|].
intros a Ab;rewrite Mz;apply Outside;right;change(w2n dst+64<=w2n a);lia.
Qed.
Local Transparent ep_bodyof.


Local Opaque ep_bodyof.


(* ws_account_leaf keeps any protected words lying in [bs, h) where h is its entry heap pointer: the sponge state and padding
   sit below bs, the digest goes to its fresh block at h, the nibbles below bs, and it releases back to h. *)


Import Qz1d9d Qz975 Qz977 Qzd13 Qz5f Qz16e1 Qz51.






Local Transparent ep_bodyof.


Local Opaque ep_bodyof.
Section WsDirect.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
(* Facts at the entry of the witness account read: the static sponge and nibble buffers end below bs, the arenas are ordered,
   and the witness footprint lies at or above bs. *)




End WsDirect.
End Qz1d9e.

Module Qz1d9f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz1d99 Qz1cc2 Qz1d88 Qz3 Qz13d6 Qz16f9 Qz1d9e Qz1688 Qzd18 Qz17 Qz1242 Qz19d Qz31f Qz7e Qz119b Qz1a3 Qz5 Qz100d Qz1d Qz8b Qz5f Qz4b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.


Import SourceSemantics.

Lemma world_trie_frame input ctxt s0 k sys s t bs args b ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys world_body s ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
forall site x,lreach world_body s site x ->
Qz7e.entry_call x(strlit "trie_lookup")args b ls rt ->
evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->
unchanged_above x t scratchStart.
Proof.
intros D start main M Sys Path G Limit site x L En Run.
pose proof(reached_trans _ _ _ _ _ _ Path(lreach_reached _ _ _ _ L))as Site.
pose proof(path_code _ _ (proj1 M) _ _ (reached_trans _ _ _ _ _ _ Sys Site))as C.
destruct(initialized_system_nibble_order input ctxt s0 k sys site x D Sys Site)as(bs' & nib & B & N & Bound).
destruct(sys_key_address input ctxt s0 k sys D Sys)as(base & Bg & All).
rewrite G in Bg;injection Bg as <-.
destruct(All _ _ Site)as(Bx & _);rewrite B in Bx;injection Bx as <-.
assert(Fn:FLOOKUP guest_table(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(function_body guestFn_trie_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(trie_lookup_frame (set_locals ls(dec_clock x))t v nib C N ltac:(lia) Run)as(_ & Keep).
intros a A;change scratchStart with (w2n heap_limit)in A;exact(Keep a ltac:(lia)).
Qed.


Definition world_pending {F}(x:state 64 F) (floor:N):=
(forall site y args,lreach world_body x site y ->calls_here site(strlit "rlp_decode_fully")args ->guest_arenas y) /\
forall site y f args b ls rt z v,
lreach world_body x site y ->calls_here site f args ->
(f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256") ->
Qz7e.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
unchanged_above y z floor.

Definition world_sites {F}(h:state 64 F)(rec:word 64):=
forall x z v sp,reached(function_body guestFn_op_sload)h world_body x ->
scratch_value sp(globals x) ->w2n sp<=w2n rec ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->
world_pending x (w2n rec).

Theorem initialized_read_frames input ctxt s0 k sys h rec bs pl rows n bo arr tx log builder msg fence first ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
mapped start ->reached Qz1d.entry_call start main sys ->reached main sys (function_body guestFn_op_sload)h ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n heap_limit ->
world_sites h rec ->read_site_frames h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start main M Sys Path G Limit Sites p s args b ls rt t v L Here En Run (Ms & _) Bank.
destruct(proj1(proj2(proj1 Bank)))as(base & cap & top & _ & _ & Ptr & Bound & _).
assert(Fn:FLOOKUP guest_table(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(read_storage_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (proj1 Ms) En Fn)as ->.
pose proof(reached_child _ _ _ _ _ _ (lreach_reached _ _ _ _ L)(Qz1242.call_child _ _ _ _ _ _ _ Here En))as Enter.
refine(world_read_at (set_locals ls(dec_clock s))top (w2n rec) Ms Ptr Bound _).
intros x z val Route Sp End.
pose proof(reached_trans _ _ _ _ _ _ Enter Route)as Visit.
destruct(Sites x z val top Visit Sp Bound End)as(Arena & Rest).
split;[exact Arena|].
intros q y f inputs body local sh u rv At Call Leaf Entry Body.
destruct Leaf as[Root|[Trie|[Hash| ->]]].
- exact(Rest q y f inputs body local sh u rv At Call (or_introl Root) Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call (or_intror(or_introl Trie)) Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call (or_intror(or_intror Hash)) Entry Body).
- intros a A;exact(world_trie_frame input ctxt s0 k sys x u bs inputs body local sh rv D M Sys
(reached_trans _ _ _ _ _ _ Path Visit)G Limit q y At Entry Body a
(N.le_trans _ _ _ (executing_stack_floor s ev rec(proj1 Bank))A)).
Qed.
End Qz1d9f.

Module Qz1da0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz441 Qz1d88 Qz1d9f Qz3 Qz2f4 Qz16f1 Qz17 Qz60f Qz62f Qz43c Qz31f Qz7e Qz9ff Qz119b Qz1a3 Qz5 Qz100d Qz1d Qz8b.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import asm.
Import Ast.
Import Parameters.


Import SourceSemantics.



Definition rlp_site:=is_call_to(strlit "rlp_decode_fully").
Example rlp_excluded:
forallb(excluded_entry rlp_site arena_family)(functions guestAst)=true /\
forallb(excluded_entry rlp_site init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition world_writers {F}(x:state 64 F)(floor:N):=
forall site y f args b ls rt z v,
lreach world_body x site y ->calls_here site f args ->
(f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256") ->
Qz7e.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
unchanged_above y z floor.


Theorem world_sites_from_writers {F}(start h:state 64 F)rec lower:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz1d.entry_call start (function_body guestFn_op_sload)h ->
lower<=clock(snd(evaluate(function_body guestFn_op_sload,h))) ->
unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
(forall x z v sp,reached(function_body guestFn_op_sload)h world_body x ->
scratch_value sp(globals x) ->w2n sp<=w2n rec ->
evaluate(world_body,x)=(Some(panSem.Return v),z) ->lower<=clock z ->
world_writers x(w2n rec)) ->
world_sites h rec.
Proof.
intros M Base H Time U P Writers x z v sp At Ptr Low Run.
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
split;[|exact(Writers x z v sp At Ptr Low Run ltac:(lia))].
intros site y args L Here.
pose proof(lreach_reached _ _ _ _ L)as LocalSite.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(reached_return_time _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:rlp_site site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
refine(paired_source_arena rlp_site start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)
eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End Qz1da0.

Module Qz1da1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da0 Qz1d88 Qz3 Qz1c8f Qz2b8 Qz123e Qz101b Qz1c7b Qz19d Qz31f Qz7e Qz1a3 Qz5 Qz100d Qz117c Qz1d Qz8b Qz2b7.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Local Opaque guestAst.



Theorem world_hash_high input ctxt s0 k en p s args b ls rt t v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start world_body en ->
lreach world_body en p s ->calls_here p(strlit "keccak256")args ->
Qz7e.entry_call s(strlit "keccak256")args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
unchanged_above s t scratchStart.
Proof.
intros D start Origin Lex Here Enter Run addr High.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code en=guest_table)by exact(path_code _ _ C0 _ _ Origin).
pose proof(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ Lex))as At.
pose proof(lreach_code _ _ _ _ C Lex)as Cs.
pose proof Enter as(vs & Av & _).
destruct(Qz1c7b.entry3 s _ _ _ _ _ args vs b ls rt Cs k_decls Av Enter)as(src & nw & out & -> & -> & _).
assert(W:table_writes_separate (function_body guestFn_keccak256)(set_locals ls(dec_clock s))addr).
{ refine(initialized_hash_writes input ctxt s0 k p s args _ ls rt addr D At Enter _ nw out Av eq_refl eq_refl _ _ High).
- exact(kc_const_len world_body en s p args 32 eq_refl ltac:(vm_compute;reflexivity) Lex Here _ nw Av eq_refl).
- refine(ptracker_site(strlit "keccak256")2 world_body en C _ p s args eq_refl Lex Here _ out Av eq_refl).
intros y sh xs tl u Alloc.
destruct(initialized_allocation_room input ctxt s0 k y sh xs tl u D
(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ Alloc)))as(hp & Ptr & Lo & Hi & Al).
exists hp;auto. }
exact(run_memory_cell _ (set_locals ls(dec_clock s)) addr Cs W
(function_body guestFn_keccak256,set_locals ls(dec_clock s))(reached_root _ _)ltac:(vm_compute;reflexivity) _ t Run).
Qed.

Definition world_state_reads {F}(x:state 64 F)(floor:N):=
forall site y f args b ls rt z v,
lreach world_body x site y ->calls_here site f args ->
(f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie") ->
Qz7e.entry_call y f args b ls rt ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
unchanged_above y z floor.

Theorem world_read_writers input ctxt s0 k x floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start world_body x ->scratchStart<=floor ->
world_state_reads x floor ->world_writers x floor.
Proof.
intros D start At Low Reads site y f args b ls rt z v L Here [R|[T| ->]] En Run.
- exact(Reads site y f args b ls rt z v L Here (or_introl R) En Run).
- exact(Reads site y f args b ls rt z v L Here (or_intror T) En Run).
- intros a A;exact(world_hash_high input ctxt s0 k x site y args b ls rt z v D At L Here En Run a(N.le_trans _ _ _ Low A)).
Qed.
End Qz1da1.

Module Qz1da2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2b8 Qz5 Qz7e Qz19d Qz1a3 Qz31c Qz43e Qz440 Qz6da Qz4ac Qz2f6 Qz38f Qz2f4 Qz43b Qz441 Qz31f Qz444.
Open Scope N_scope.
Import Qz6db Qz18e6 Qz9b7 Qz6d1 Qz6d8 Qz9e0 Qz51.
Example witness_outside_arena_writers:
forallb(excluded_entry account_witness_site arena_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem depth_witness_order {F}(en st:state 64 F) cap:
code en=guest_table ->scratch_order cap(globals en) ->
reached depth_prepare en after_block_read st ->scratch_order cap(globals st).
Proof.
intros Code Init To.
assert(Prior:before_depth_marks en cap 0).
{ intros u sh tail At _;exact(depth_reached_order en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached depth_prepare en p s ->
(directly_safe p /\scratch_order cap(globals s)) \/excludes_site account_witness_site arena_family p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(path_code _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe & Range)|Closed].
+ destruct(arena_child_class _ _ _ _ H C Safe)as[Child|Writer].
* left;split;[exact Child|exact(depth_child_order en cap 0 Code Prior _ _ _ _ Path Safe Range H (N.le_0_l _))].
* right;destruct Writer as(f & args & ls & sh & In & _ & Enter & _).
exact(excluded_body account_witness_site arena_family witness_outside_arena_writers _ _ _ _ _ _ C Enter (arena_writer_allowed f In)).
+ right;exact(exclusion_step account_witness_site arena_family witness_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_ & Good)|Bad];[exact Good|].
pose proof(excluded_reach _ _ witness_outside_arena_writers _ st _ st (path_code _ _ Code _ _ To) Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.

Theorem ordinary_witness_scratch_cap {F}(start after depth st:state 64 F)frame:
code start=guest_table ->reached Qz1d.entry_call start depth_prepare depth ->
memory_globals depth=memory_globals after ->opened_child_layout after frame ->
reached depth_prepare depth after_block_read st ->
exists sp,FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame+168.
Proof.
intros C At Eq (_ & _ & r & Cr & Gap) To.
destruct(reached_depth_record_order start depth C At)as(_ & rec & Name & Order).
rewrite(f_equal snd Eq:globals depth=globals after),Cr in Name;injection Name as <-.
destruct(depth_witness_order depth st _ (path_code _ _ C _ _ At)Order To)as(fp & sp & Fp & Sp & Range).
exists sp;split;[exact Sp|lia].
Qed.
End Qz1da2.

Module Qz1da3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz3 Qz5 Qz7e Qz19d Qz1d Qz17 Qz1a3 Qz46c Qz46b Qz320 Qz2f4 Qz3a5 Qz6ca Qz975 Qz4cb Qz63 Qz162 Qz4b Qz1 Qz5da Qz5f2 Qz99b Qz5f5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzd0e Qz634 Qz5db Qz5d9 Qz5f9.

Import alignment.

Import extra.

Import Qz31f Qzd0f Qz6c5 Qzfd9 Qz7 Qz6a2 Qz3fa Qz3fc Qz400 Qz436 Qz46 Qz46a Qz39b Qz638.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qzfda Qz10a1 Qzfe3 Qz435 Qz2f5 Qz4b8.
Local Abbreviation query:=(function_body guestFn_ws_get_account_optional).

Import Qzc7e Qz10c0 Qz10a2 Qz10b5 Qz10a3 Qz10eb.
Theorem witness_hash_destination {F}(s caller:state 64 F) low:
code s=guest_table ->pointer_property(above_floor low)s ->reached query s account_hash caller ->
exists dst,has_word caller(strlit "h")dst /\low<=w2n dst /\w2n dst+32<=w2n heap_limit.
Proof.
apply(scoped_fresh_destination query s caller low account_hash Qz6ca.hash_tail (strlit "h")32 hash_site hash_seq_mark hash_bind_mark);
first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|vm_compute;reflexivity|reflexivity|vm_compute;discriminate].
Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=guest_table ->reached query en p s ->
calls_here p(strlit "keccak256")args -> hash_site p=true.
Proof.
intros C At Here;pose proof(excluded_reach _ _ (proj1 only_lookup_hash) query en p s C ltac:(vm_compute;reflexivity) At) as Good.
destruct p;cbn[calls_here] in Here;try contradiction;destruct Here as[-> _];lazymatch type of Good with other_dispatch_hash ?p=false=>change(negb(hash_site p)=false) in Good end;
exact(proj1(Bool.negb_false_iff _) Good).
Qed.
Theorem witness_hash_preserves_word {F}(en u t:state 64 F)(low:N) ret:
code en=guest_table ->pointer_property(above_floor low)en ->
(forall v,reached query en account_hash v ->keccak_scratch_layout v sponge_state_address sponge_pad_address sponge_frontier) ->
reached query en hash_body u ->
evaluate(hash_body,u)=(Some(panSem.Return ret),t) ->
forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=low ->memory t a=memory u a.
Proof.
intros C Initial Layout At Run.
destruct sponge_entry_checks as(Decl & Parents & Mark).
destruct(reached_incoming sponge_header (fun _=>false)sponge_name Decl Parents query en u hash_body C eq_refl eq_refl At Mark)
as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(witness_hash_site en caller site args C Visit Here)as Mat.
apply exact_account_hash in Mat;subst site;cbn [calls_here]in Here;destruct Here as[_ <-].
destruct(witness_hash_destination en caller _ C Initial Visit)as(dst & Out & Low & End).
destruct(Layout _ Visit)as(St & Pad & As_ & Ap & Rs & Rp).
destruct Enter as(vs & A & L & Tick).
change(extra.OPT_MMAP(eval caller)account_hash_args=Some vs)in A;cbn [account_hash_args extra.OPT_MMAP eval]in A;unfold has_word in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[val|]in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(path_code _ _ C _ _ Visit),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _|discriminate L].
intros a Floor Pos.
lazymatch type of Run with evaluate(_,?entry)=_=>apply(word_keccak256_preserves_frame entry t sponge_state_address sponge_pad_address dst 20 ret
(path_code _ _ C _ _ Visit) St Pad eq_refl eq_refl ltac:(change(20<18446744073709551616);lia) As_ Ap
ltac:(pose proof(w2n_lt sponge_frontier);lia) ltac:(pose proof(w2n_lt sponge_frontier);lia)
ltac:(pose proof(w2n_lt heap_limit);lia) Run (word_points_to a(memory entry a)))end.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End Qz1da3.

Module Qz1da4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qz101b Qze5.
Import Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50 Qzdef Qzd6b.
Import Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz162 Qz4b Qz1a3 Qze5f Qzed2 Qz2df Qz2b2.
Import Qz2d9 Qzc Qz10 Qz7f Qz1a8 Qz4fa Qz45b Qzed3 Qz4f4 Qz4eb.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qzed8 Qz45f Qz51 Qzede Qzedf Qzedb Qzedd Qz464 Qzef5 Qzef4 PlacedSites.
Import Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7.
Import Qz944 Qzfc9 SiteEm Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8.
Import Qzfb9 Qzf9e Qzfcc Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3.
Import Qz943 HandlerFam3 Qzfd4 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3.
Import Qz100a Qz1a4 Qza4 Qz1be Qz100b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100d.
Import Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qzf9c Qze4 Qzf9b Qz100e Qz1016 Qz1017 Qz1018.
Import Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qzfbc Qz1015 Qz49 Qz2a0 Qz101c Qz8d9 Qz123d.
Import Qz123e Qz123f Qz1240 Qz1241 Qz1037 Qz5f5 Qz14b3 Qz5d9 Qz5da Qz316 Qz1d Qz5db.
Import Qz31a Qz5dd Qz1673 Qz166d Qz166e Qz1671 Qze75 Qz4d1 Qz1006 Qz1674 Qz6ba.
Import Qz975 Qz6ca Qz972 Qz973 Qz79b Qz123 Qzfd7 Qz29d Qz9dc Qzfd8.
Import Qzd0e Qzfda Qzfdb Qz977 Qz6c5 Qz159 Qz9de Qzd0f Qz5fa Qz436.
Import Qz46b Qz22 Qz31c Qz320 Qz99a Qz97e Qz431 Qz442 Qz6c0 Qz2f0 Qz400 Qz655.
Import Qz654 Qz5f7 Qz5ed Qz4b8 Qz4cb Qz5f8 Qz631 Qz3a4 Qz9e3 Qzd13 Qz5f9.
Import Qzfdd Qz60f Qz5d6 Qz4c1 Qz63b Qz630 Qz9b3 Qz632 Qz349 Qz5f2.
Import Qz633 Qz659 Qz3ac Qz46c Qz46a Qzd6c Qz638 Qz954 Qz6b8 Qz5f3 Qz634 Qz652.
Import Qzfed Qzfec Qzfee Qz19e Qz8c Qz5d2 Qz6a2 Qzd10 Qzaea Qzfd9.
Import Qzfeb Qzfde Qz196 Qzd7 Qza8 Qz126 Qz131 Qz197 Qz48 Qz3e Qz150 Qz3c3.
Import Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz352 Qz93f Qz9b0 Qzee0 Qz940 Qzee6.
Import Qzee7 Qz6d1 Qz43e Qz2f6 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qz2a8.
Import Qz337 Qzfa4 Qzfcd Qzfef Qzff5 Qzff6 LowCells Qzff7 Qzff8 Qzffb Qzffc Qzdc8.
Import Qz843 Qzffd Qzffe Qzfff Qz4d6 Qz1000 Qz1004 Qz437 Qz4da.
Import Qz4d9 Qz1675 Qz1676 Qz1001 Qz1003 Qzd86 Qz4d5 Qz1002 Qz1672 Qz1670 Qz996.
Import Qzcda Qzd63 Qzd6a Qzd64 Qzd62 Qz9ec Qz1502 Qz684 Qzc2c Qz1569 Qz9ff Qza12.
Import Qz1568 Qz1134 Qz9b7 Qz1521 Qz14f3 Qz14d5 Qzced Qz99b Qz6b7 Qzcef Qz147d Qzd56.
Import Qz1567 Qz1557 Qzae9 Qz1471 Qz1566 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qz151c.
Import Qz14f2 Qzde3 Qz993 Qzde5 Qzcfa Qz146f Qz1544 Qze63 Qzd66 Qz67b Qzd82 Qz889.
Import Qz6b5 Qz6b0 Qzc30 Qzea7 Qzf31 Qz1560 Qz9fd Qz183 Qz66d Qz159b Qza15 Qzb33.
Import Qzb34 Qzb1e Qz191 Qz5f6 Qz99c Qz516 Qz9b4 Qz9bf Qz9c8 Qz4be Qz19b Qz43a.
Import Qz9cc Qz6af Qz6b1 Qz9b5 Qz9c3 Qz681 Qz9c4 Qz9e6 Qz9e5 Qz9ed Qz9e4.
Import Qz9e2 Qz792 Qza00 Qz384 Qz9a8 Qz194 Qza01 Qza09 Qza0a Qza0b Qza14 Qza02.
Import Qzb18 Qzb19 Qzb35 Qzb1a Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f.
Import Qz7fa Qzbd1 Qzbd4 Qzc6d Qzc76 Qzc78 Qzca2 Qzca3 Qzc98 Qzc6c Qzca4 Qzcaa.
Import Qzca8 Qzcab Qz5ea Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qzcd0.
Import Qz1c7 Qzcd3 Qzcd2 Qzcd6 Qzcdb Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28 Qzd4a.
Import Qzd48 Qzd46 Qzd4b Qzd5c Qzd5d Qzce4 Qzce6 Qzce5 Qzc2f Qzd5e Qzd5f Qzd54.
Import Qzd57 Qzc2d Qzd60 Qz5c4 Qz9f7 Qz66e Qz9fc Qzd65 Qzd75 Qz6b3 Qzde6 Qz43d.
Import Qz319 Qz1ad Qzd0d Qzd19 Qzd18 Qzde7 Qzea5 Qz891 Qzea6 Qz60 Qz159c Qz156a.
Import Qz159d Qze61.
Import Qz1688.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Qzff1 Qz167b Qz167e Qz167d Qz1689 Qz168a.
Import Qz168b Qz167f Qz1243 Qz168d Qz1690 Qz168e Qz1691.
Import Qzc97 Qz1694 Qz1680 Qz1681 Qz1682 Qz1683.
Import Qzeed Qz1679 Qz1678 Qz167a Qz4b7 Qz1684 Qz71 Qz72 Qzeba Qz62f Qz167c.
Import Qz94 Qz4a Qz356 Qz357 Qz3c Qz95 Qz105 Qz77 Qz358 Qz359.
Import Qz38b Qz7a Qz30f Qz303 Qz78 Qz304 Qz1d9 Qz7b Qz387 Qz249 Qze6.
Import Qz3b6 Qz37f Qz386 Qz4d Qz61 Qz2 Qz3b7 Qz4c Qz3b8 Qz3b9.
Import Qz1b Qz31 Qz29f Qz3bb Qz3ae Qz33d Qzca Qz3bc Qz75 Qz3bd Qz3bf.
Import Qz3be Qz3c0 Qz3c1 Qz3c2 Qz3c4 Qz3c5 Qz3c6 Qz3c7 Qz3c8 Qz37e Qz3c9 Qz3cc.
Import Qz9a Qz3ce Qz3cd Qz3cf Qz3d0 Qz342 Qz33c Qz3d1 Qz42a Qz42d Qz42e.
Import Qz42f Qz430 Qz3f7 Qz427 Qz435 Qz434 Qz432 Qz317 Qz318 Qz346 Qz327 Qz323.
Import Qz2f7 Qz443 Qz447 Qz43c Qz1c6 Qz611 Qz5ef Qz612 Qz62e Qz448.
Import Qzef1 Qz474 Qz354 Qzff0 Qzdf2 Qzff3 Qzff4 Qz1685 Qz1686 Qz9d3 Qz1005 Qz1687.
Import Qz44e Qz322 Qz34e Qz34f Qz469 Qz2c9 Qz195 Qz4d0 Qz4ba Qz2cd Qz4d2.
Import Qza6 Qz4d4 Qz4bb Qz2c7 Qz199 Qz70 Qz399 Qz3a8 Qz3a7 Qz4db Qz4dc Qz9ba.
Import Qz9be Qz9c0 Qz9bc Qz9b6 Qz9c1 Qz743 Qz315 Qz65a Qz321 Qzd87 Qzdcf.
Import Qz1695 Qz169b.
Import Qz168f Qzb30 Qzb2d Qz1692 Qz1693 Qz1698 Qz169a Qz1699 Qz4 Qz1697 Qz1244.
Import Qz5eb Qz1ce Qz8 Qz3af Qz401.
Import Qz169d Qz169c.
Import Parameters SourceSemantics.
Import option.
Import Qz13a6 Qz1245 Qz1246 Qz1247 Qzcb4 Qzcb2 Qz2fd Qzcb5 Qzcb0 Qzcb1 Qz1a0 Qz19f.
Import Qz1c8 Qz3b2 Qz40 Qz3f Qzcad Qz52 Qz13 Qzcb3 Qz0 Qz32 Qz91 Qz7c.
Import Qz2fe Qz4e8 Qzcae Qzcaf Qz35 Qz36.
Import Qz12f8 Qza20 Qza21 Qz9cc Qz5ea Qz1244 Qz99a Qz5eb Qz169c Qz169e.
Import Qz890 Qz15d Qz63a Qz63c Qz63d Qz650 Qz651 Qz64b Qz5c5 Qz161.
Import Qz186 Qz17c Qz653 Qz525 Qz5e0 Qz5c6 Qz562 Qz656 Qz657 Qz5d0 Qz658 Qz52c.
Import Qz5ce Qz65e Qz65d Qz65f Qz664 Qz665 Qz67d Qz67a Qz67e.
Import Qz15c Qz67f Qz157 Qz538 Qz15a Qz53e Qz577 Qz59c Qz560 Qz54c Qz598 Qz535.
Import Qz680 Qz69c Qz69a Qz68e Qz696 Qz69d Qz5d1 Qz685 Qz69e Qz682 Qz6ae.
Import Qz6ad Qz6b2 Qz6b4 Qz9c9 Qz9ca Qz9cb Qz9b2 Qz9cd Qza1f.
Import Qz169f Qz16a1 Qzca8.
Import Qzca7 Qzcea Qzce9 Qz16a0.
Import Qz16ac Qz16ab.
Import Qz16aa Qz31b Qz31d Qz31e Qz45 Qz16a8 LinRel Qz16a7 Qz16a2 Qz16a3 Qz16a4 LinDom.
Import Qz385 Qzd0 Qz16a9.
Import Qz16ad Qz16b1 Qz16c4 Qz16c3 Qz1698.
Import ZArith.
Import Qz124f Qz13a5 Qz16ae Qz16af Qz16b0 Qz16b5 Qz16b4 Qz16b9 Qz16bb Qz1250 Qz16b3 Qz16b7.
Import Qz945 Qz50b Qz5e5 Qz976 Qz16bf Qz16be RmdEffect ShaEffect.
Import Qz16c5.

Import Qz16d9 Qzccb Qz169c Qz169f Qz16a1 Qzca8.
Import Qz3ff Qz16c6 Qz16c9 Qzbe7 Qzca5 Qz16cb Qz5e2 Qz16cd Qz1012 Qz16ce Qzfdc.
Import Qz10b9 Qz16cf Qz16d0 Qz16d3 Qzcb7 Qzccc Qz16d4 Qz16d5 Qzcca Qz16d6 Qz16d7.
Import Qz16d8 Qzcb6 Qz13ac Qz13a9 Qz13aa Qz13ab Qz13a8 Qzcbe Qz16da.
Import Qz16dc Qz16dd Qz16de Qz16df Qz16e0 Qz16e1 Qz16e3.
Import Qz1245 Qz1242 Qz1240 Qz1018 Qzff5.
Import Qz186 Qz9f8 Qz15e Qz181 Qz17c Qz17f Qz170.
Import Qz16e9.
Import Qz53b Qz832 Qz53e Qz538 Qz534 Qz155 Qz535 Qz157 Qz15c Qz183 Qzdb Qz1 Qz9fa Qzd6c Qz9f7 Qz599 Qz161 Qz162 Qz93e Qz16db Qz100e Qz1684 Qz1686 Qz16e4 Qz16e5 Qz100d Qz101c Qz9fd Qz328 Qz1680.
Import Qz16ea Qz554 Qz187 Qz2b Qz178 Qz63 Qz49 Qz15a Qz184 Qz5c4 Qz3e Qza1.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Theorem node_post_cap {F}(s t:state 64 F) tab keys nodes order pos size stride cap free next heap ret:
node_ready s tab keys nodes order pos size stride cap free next heap ->
evaluate(function_body guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
exists idx keys' nodes' order' cap',ret=ValWord idx /\leaf_array_layout t tab idx size stride keys' nodes' order' pos cap' /\cap<=cap' /\
((keys',nodes',order',cap')=(keys,nodes,order,cap) \/(w2n heap<=w2n keys' /\w2n heap<=w2n nodes' /\w2n heap<=w2n order')).
Proof.
intros(C & T & Lay & Head & Hp & Lo & Hi & Cap & Fit & Large & Sz & Nx & Gr & Pool) Run.
pose proof Lay as((NL & NR & OR) & KL & KR & PB & SW & S0 & S8 & S32 & S40 & S24 & S48).
pose proof(w2n_lt tab)as Ht.
assert(Tf:w2n tab+88<=dimword 64)by(pose proof(w2n_lt heap_limit);lia).
destruct(classic(free=n2w 0))as[F0|Fz].
- subst free;destruct(N.le_gt_cases(w2n next)cap)as[Le|Gt].
+ assert(Hd:forall off w,(off,w)=(72,n2w 0) \/(off,w)=(64,next) \/(off,w)=(80,n2w cap) ->memaddrs s(tab+n2w off)%w /\gas_cell s tab off=panSem.Word w).
{ intros off w Cs;apply Head;tauto. }
assert(Bn:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Le).
destruct(allocate_unused_node s t tab next(n2w cap)ret T Hd Bn Run)as(-> & _ & Fr).
exists next,keys,nodes,order,cap;split;[reflexivity|split;[|split;[lia|left;reflexivity]]].
apply(leaf_layout_frame s t _ _ _ _ _ _ _ _ _(insertion_leaf_layout s _ _ _ _ _ _ _ _ next Lay Le Sz)).
* exact(proj1(evaluate_invariants _ _ _ _ Run)).
* intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
+ destruct(Gr Gt)as(Ub & Pb).
destruct(unused_allocation_header s t tab heap next cap stride ret C T Head Hp Lo Hi Cap Fit Large Run)as(-> & _).
assert(Sl:growth_leaf_slots s tab size pos).
{ split;[exact S0|split;[exact S24|]];intros f[->|[->| ->]];[exact(proj1 S32)|exact(proj1 S40)|exact(proj1 S48)]. }
destruct(grown_node_leaf_layout s t tab heap next size stride pos cap(ValWord next)C T Head Hp Lo Hi Cap Fit Large Sl
(conj Gt Ub)Pb SW Sz Run)as(nodes' & order' & L').
exists next,heap,nodes',order',(2*cap);split;[reflexivity|split;[exact L'|split;[lia|right]]].
pose proof L' as((NL' & NR' & OR') & _ & _ & KL' & KR' & _);lia.
- destruct(Pool Fz)as(frontier & live & rest & Pl & Sep & Fr0 & Acc).
destruct(pop_free_node s t tab nodes frontier live free rest cap ret Pl Sep Fr0 S40 Acc C T Run)as(-> & _ & _ & _ & _ & Fr).
pose proof Pl as(_ & _ & All & _);inversion All as[|? ? [In0 _] _];subst.
exists free,keys,nodes,order,cap;split;[reflexivity|split;[|split;[lia|left;reflexivity]]].
apply(leaf_layout_frame s t _ _ _ _ _ _ _ _ _(insertion_leaf_layout s _ _ _ _ _ _ _ _ free Lay ltac:(lia)Sz)).
+ exact(proj1(evaluate_invariants _ _ _ _ Run)).
+ intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
Qed.
Lemma nr_bind {F}(e:state 64 F) tab keys nodes order pos size stride cap free next heap vs bd ls rt:
node_ready e tab keys nodes order pos size stride cap free next heap ->
extra.OPT_MMAP(eval e)[Var Local(strlit "t")]=Some vs ->lookup_code(code e)(strlit "htab_new_node")vs=Some(bd,(ls,rt)) ->
bd=function_body guestFn_htab_new_node /\node_ready(set_locals ls(dec_clock e))tab keys nodes order pos size stride cap free next heap.
Proof.
intros(C & T & Lay & Head & Hp & Lo & Hi & Cap & Fit & Large & Sz & Nx & Gr & Pool) Args Lk.
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in T;rewrite T in Args;cbn in Args;injection Args as <-.
unfold lookup_code in Lk;rewrite C,nn_lookup in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
split;[reflexivity|].
split;[exact C|split;[unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|]].
split;[exact Lay|split;[exact Head|split;[exact Hp|]]].
split;[exact Lo|split;[exact Hi|split;[exact Cap|split;[exact Fit|split;[exact Large|split;[exact Sz|split;[exact Nx|split;[exact Gr|]]]]]]]].
intros Fz;destruct(Pool Fz)as(fr & live & rest & (H72 & Nd & All & Links) & Sep & Fr & Acc).
exists fr,live,rest;split;[|exact(conj Sep(conj Fr Acc))].
split;[exact H72|split;[exact Nd|split;[exact All|]]].
exact(pool_links_frame e(set_locals(FEMPTY |++ [(strlit "t",ValWord tab)])(dec_clock e))nodes _ Links(fun _ _=>eq_refl)).
Qed.
Lemma seq_store_ret {F}(s t:state 64 F) de dv q v:evaluate(Seq(panLang.Store de dv)q,s)=(Some(panSem.Return v),t) ->
exists u,evaluate(panLang.Store de dv,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Store de dv,s))as[[r|]u]eqn:Es;[|exists u;split;[reflexivity|exact E]].
exfalso;injection E as -> _;rewrite evaluate_eqn in Es;cbn[evaluate_body]in Es.
destruct(eval s de)as[[[w]| |]|];try discriminate Es;destruct(eval s dv);try discriminate Es;destruct(mem_stores _ _ _ _);discriminate Es.
Qed.
Lemma ret_var {F}(s t:state 64 F) k v:evaluate(panLang.Return(Var Local k),s)=(Some(panSem.Return v),t) ->
FLOOKUP(locals s)k=Some v /\memory t=memory s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)k)as[v0|];[|discriminate E];destruct(_<=?_);[|discriminate E].
injection E as <- <-;split;reflexivity.
Qed.
Lemma node_eval_fwd {F}(s:state 64 F) nk ik nodes i c:FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->
eval s(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const c])=Some(ValWord(node_field_word nodes i c)).
Proof. intros Hn Hi;cbn[eval extra.OPT_MMAP];rewrite Hn,Hi;cbn;unfold node_field_word;rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma node_store_keep {F}(s u:state 64 F) nk ik dv tab nodes order cap i c(y:word 64):
evaluate(panLang.Store(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const(n2w c)])dv,s)=(None,u) ->
FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->(exists x,eval s dv=Some(ValWord x)) ->
array_ranges tab nodes order cap ->w2n i<=cap ->c<32 ->y=(tab+n2w 40)%w ->
memory u y=memory s y /\locals u=locals s.
Proof.
intros E Hn Hi V Ar I C ->;split;[|exact(proj1(store_locals _ _ _ _ E))].
apply(store_word_frame s u _ _ _ E);[|exact V].
exists(node_field_word nodes i(n2w c));split;[exact(node_eval_fwd s nk ik nodes i _ Hn Hi)|exact(hdr_node tab nodes order cap 40 i c Ar ltac:(lia)I C)].
Qed.
Theorem int_post {F}(c z:state 64 F) tab keys nodes order pos size stride cap free next heap bw v:
node_ready c tab keys nodes order pos size stride cap free next heap ->FLOOKUP(locals c)(strlit "bit")=Some(ValWord bw) ->
evaluate(function_body guestFn_htab_new_internal,c)=(Some(panSem.Return v),z) ->
exists idx nodes' cap',v=ValWord idx /\w2n idx<=cap' /\cap<=cap' /\memory z(tab+n2w 40)%w=Word nodes' /\
w2n nodes'+(cap'+1)*32<=w2n heap_limit /\((nodes',cap')=(nodes,cap) \/w2n heap<=w2n nodes').
Proof.
intros Rd Bt E;pose proof Rd as(C & T & _);unfold has_word in T.
cbn[function_body guestFn_htab_new_internal body]in E.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & bd & ls & rt & val & z1 & u & A & Lk & Run & Tail & ->).
destruct(nr_bind c _ _ _ _ _ _ _ _ _ _ _ vs bd ls rt Rd A Lk)as(-> & Rd').
destruct(node_post_cap _ z1 _ _ _ _ _ _ _ _ _ _ _ _ Rd' Run)as(idx & keys' & nodes' & order' & cap' & -> & Lay' & Le & Arr).
pose proof Lay' as(Ar' & Ix & _ & _ & _ & _ & _ & _ & _ & S40 & _ & _).
set(s1:=set_var(strlit "n")(ValWord idx)(set_locals(locals c)z1))in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(vn & u2 & Evn & Run2 & Zu).
assert(Ts1:FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab))by(unfold s1;lk;exact T).
pose proof(tab_ld s1 tab _ vn Ts1 Evn)as Vn;change(memory s1)with(memory z1)in Vn;unfold leaf_table_slot,gas_cell in S40;rewrite(proj2 S40)in Vn;subst vn.
set(s2:=set_var(strlit "nodes")(Val(Word nodes'))s1)in Run2.
assert(Ln:FLOOKUP(locals s2)(strlit "nodes")=Some(ValWord nodes'))by(unfold s2;lk;reflexivity).
assert(Li:FLOOKUP(locals s2)(strlit "n")=Some(ValWord idx))by(unfold s2,s1;lk;reflexivity).
assert(Lb:FLOOKUP(locals s2)(strlit "bit")=Some(ValWord bw))by(unfold s2,s1;lk;exact Bt).
pose proof Ar' as(_ & NR & OrderFit).
destruct(seq_store_ret _ _ _ _ _ _ Run2)as(s3 & E3 & Run3).
destruct(node_store_keep _ _ _ _ _ _ _ _ _ _ _ _ E3 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M3 & L3).
destruct(seq_store_ret _ _ _ _ _ _ Run3)as(s4 & E4 & Run4).
rewrite<-L3 in Ln,Li,Lb.
destruct(node_store_keep _ _ _ _ _ _ _ _ _ _ _ _ E4 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M4 & L4).
destruct(seq_store_ret _ _ _ _ _ _ Run4)as(s5 & E5 & Run5).
rewrite<-L4 in Ln,Li,Lb.
destruct(node_store_keep _ _ _ _ _ _ _ _ _ _ _ _ E5 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M5 & L5).
destruct(seq_store_ret _ _ _ _ _ _ Run5)as(s6 & E6 & Run6).
rewrite<-L5 in Ln,Li,Lb.
destruct(node_store_keep _ _ _ _ _ _ _ _ _ _ _ _ E6 Ln Li ltac:(exists bw;cbn[eval];exact Lb)Ar' Ix ltac:(lia)eq_refl)as(M6 & L6).
rewrite<-L6 in Ln,Li,Lb.
destruct(ret_var _ _ _ _ Run6)as(Rv & Mu);rewrite Li in Rv;injection Rv as <-.
exists idx,nodes',cap';split;[reflexivity|split;[exact Ix|split;[exact Le|split]]].
- unfold leave_local;cbn[set_locals memory];rewrite Zu;cbn[set_locals memory];rewrite Mu,M6,M5,M4,M3;exact(proj2 S40).
- split;[lia|].
destruct Arr as[Eq|(_ & Hn & _)];[left;injection Eq as _ -> _ ->;reflexivity|right;exact Hn].
Qed.
Lemma guardA {F}(s t:state 64 F) k A:
evaluate(If(Cmp asm.Equal(Var Local k)(panLang.Const(n2w 0)))A panLang.Skip,s)=(None,t) ->ends_path A=true ->
t=s /\forall w,FLOOKUP(locals s)k=Some(ValWord w) ->w<>n2w 0.
Proof.
intros E Ep;split;[exact(ret_if_none s t _ A Ep E)|].
intros w Lw Z;subst w;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite Lw in E;cbn in E.
exact(ends_path_sound A Ep s t E).
Qed.
Lemma fd_lookup:FLOOKUP guest_table(strlit "htab_first_diff")=Some([(strlit "a",One);(strlit "b",One);(strlit "key_len",One)],(function_body guestFn_htab_first_diff,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma fd_entry {F}(y:state 64 F) k ex m b ls rt:code y=guest_table ->
Qz7e.entry_call y(strlit "htab_first_diff")[Var Local k;ex;Var Local m]b ls rt ->
b=function_body guestFn_htab_first_diff /\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "key_len")=FLOOKUP(locals y)m.
Proof.
intros C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C,fd_lookup in Lk.
cbn[extra.OPT_MMAP]in Args.
destruct(eval y(Var Local k))as[v0|];[|discriminate Args];destruct(eval y ex)as[v1|];[|discriminate Args];
destruct(eval y(Var Local m))as[v2|]eqn:E2;[|discriminate Args];cbn in Args;injection Args as <-.
destruct(_ && _)%bool in Lk;[injection Lk as <- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;cbn[eval]in E2;rewrite E2;reflexivity].
Qed.
Lemma ni_lookup:FLOOKUP guest_table(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(function_body guestFn_htab_new_internal,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma ni_entry {F}(y:state 64 F) b ls rt:code y=guest_table ->
Qz7e.entry_call y(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]b ls rt ->
b=function_body guestFn_htab_new_internal /\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "bit")=FLOOKUP(locals y)(strlit "d") /\
FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "t")=FLOOKUP(locals y)(strlit "t").
Proof.
intros C(vs & Args & Lk & _);unfold lookup_code in Lk;rewrite C,ni_lookup in Lk.
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals y)(strlit "t"))as[v0|];[|discriminate Args];destruct(FLOOKUP(locals y)(strlit "d"))as[v1|];[|discriminate Args];
cbn in Args;injection Args as <-.
destruct(_ && _)%bool in Lk;[injection Lk as <- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity].
Qed.
Lemma assign_eval {F}(s t:state 64 F) k ex:evaluate(Assign Local k ex,s)=(None,t) ->exists v,eval s ex=Some v /\t=set_var k v s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[|discriminate E].
injection E as <-;exists v;split;reflexivity.
Qed.
Definition not_store(q:prog 64):bool:=match q with panLang.Store _ _=>false |_=>true end.
Lemma no_store_reach {F} t(s:state 64 F) de dv y:forallb not_store(subs t)=true ->lreach t s(panLang.Store de dv)y ->False.
Proof. intros A L;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K;discriminate K. Qed.
Lemma node_miss {F}(s:state 64 F) jk nodes0 nodes' j c cap0 cap'(a dst hp:word 64):
FLOOKUP(locals s)(strlit "nodes")=Some(ValWord nodes') ->FLOOKUP(locals s)jk=Some(ValWord j) ->w2n j<=cap' ->
eval s(Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local jk;panLang.Const(n2w 32)];panLang.Const(n2w c)])=Some(ValWord dst) ->c<=24 ->
w2n nodes'+(cap'+1)*32<=w2n heap_limit ->(w2n a+8<=w2n hp \/ w2n heap_limit<=w2n a) ->
((nodes',cap')=(nodes0,cap0) /\(w2n a+8<=w2n nodes0 \/w2n nodes0+(cap0+1)*32<=w2n a) \/w2n hp<=w2n nodes') ->a<>dst.
Proof.
intros Hn Hj J D C Fit Ah Cs;rewrite(node_addr s _ _ nodes' j _ dst Hn Hj D).
assert(Cw:w2n(n2w c:word 64)<=24)by(rewrite w2n_n2w,N.mod_small;[exact C|change(dimword 64)with 18446744073709551616;lia]).
pose proof(w2n_lt heap_limit)as Limit;destruct Ah as[Ah|Above].
2:{ intro Eq;apply(f_equal w2n)in Eq;rewrite bounded_node_field with(cap:=cap')in Eq by lia;lia. }
destruct(node_dst_apart a nodes0 nodes' j(n2w c)cap0 cap'(w2n hp)ltac:(lia) J Cw Ah Cs)as[Lo|Hi];intro Q;subst a;lia.
Qed.
Lemma s1_addr {F}(s:state 64 F) tab ns i dst:FLOOKUP(locals s)(strlit "t")=Some(ValWord tab) ->FLOOKUP(locals s)(strlit "leaf")=Some(ValWord i) ->
memaddrs s(tab+n2w 40)%w ->memory s(tab+n2w 40)%w=Word ns ->
eval s(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 40)]);Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)])=Some(ValWord dst) ->
dst=node_field_word ns i(n2w 8).
Proof.
intros Lt Li Dm Mm E;cbn[eval extra.OPT_MMAP]in E;rewrite Lt,Li in E;cbn in E.
rewrite(proj1 WORD_ADD_0)in E;unfold mem_load,mem_load_f in E;cbn in E.
destruct(classical_dec _)as[_|N];[|contradiction].
rewrite Mm in E;cbn in E;injection E as <-;unfold node_field_word;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma ordered_transfer {F}(s t:state 64 F) nodes bits live tag:memory t=memory s ->memaddrs t=memaddrs s ->
ordered_nodes s nodes bits live tag ->ordered_nodes t nodes bits live tag.
Proof. intros M D;unfold ordered_nodes,valid_field,node_link;rewrite M,D;exact id. Qed.
Lemma wp_keep {F}(s t:state 64 F) k:evaluate(insert_loop,s)=(None,t) ->walk_preserves k insert_loop=true ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k /\state_frame t=state_frame s.
Proof.
intros E W;destruct(walk_preserves_sound k insert_loop W s t None E)as(Obs & _);specialize(Obs I).
unfold walk_observation in Obs;split;[exact(f_equal snd Obs)|exact(f_equal fst Obs)].
Qed.
Ltac nfin L Ln Lj J D Fit Ah Cs:=destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->);exact(node_miss _ _ _ _ _ _ _ _ _ _ _ Ln Lj J D ltac:(lia)Fit Ah Cs).
Theorem set_sites {F}(e x:state 64 F) hp r(a:word 64) de dv dst:
set_ready e hp r ->sok(params(strlit "htab_set"))e ->(w2n a+8<=w2n hp \/ w2n heap_limit<=w2n a) ->
arrays_apart a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(array_capacity(table_arrays_at r)) ->
lreach(function_body guestFn_htab_set)e(panLang.Store de dv)x ->hdr_de de=false ->eval x de=Some(ValWord dst) ->a<>dst.
Proof.
intros Sr So Ah Ap L Hd D.
pose proof Sr as(M & T & Hpe & _ & _ & Kw & _ & Ct);unfold has_word in T.
destruct(set_node_ready e hp r Sr)as(pos & next & live0 & slots & Rd & Pool & Bal & Nx & C2 & Sbb & Al & S8).
destruct(So(strlit "value")One ltac:(vm_compute;reflexivity))as(vv & Lv & Sv);destruct(shape_one _ Sv)as(value & ->).
assert(Ce:code e=guest_table)by exact(proj1 M).
set(tab:=table_address r)in *;set(ar:=table_arrays_at r)in *.
unfold reusable_table_contents in Ct;cbv zeta in Ct.
destruct Ct as(_ & _ & _ & _ & _ & cur & next1 & live & slots1 & _ & _ & _ & _ & _ & _ & Cases).
set(ns:=array_nodes ar)in *;set(ord:=array_order ar)in *;set(cap:=array_capacity ar)in *.
set(size:=table_bytes r)in *.
cbn[function_body guestFn_htab_set body]in L.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v1 & Ev1 & _ & L)];[discriminate E0|].
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v2 & _ & _ & L)];[discriminate E0|].
set(e2:=set_var(strlit "stride")v2(set_var(strlit "klen")v1 e))in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bd1 & ls1 & rt1 & val1 & z1 & En1 & Run1 & _ & _ & L)];[discriminate E0|].
destruct(ro_call_frame e2(strlit "htab_find_leaf")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)Ce En1 Run1)as(M1 & G1 & D1 & C1).
destruct(fl_entry e2 _ _ _ _ Ce En1)as(-> & Tl).
set(c1:=set_locals ls1(dec_clock e2))in *.
assert(Tc1:has_word c1(strlit "t")tab)by(unfold has_word;rewrite Tl;unfold e2;lk;exact T).
set(x1:=set_var(strlit "leaf")val1(set_locals(locals e2)z1))in L.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v3 & _ & _ & L)];[discriminate E0|].
set(x2:=set_var(strlit "keys")v3 x1)in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[discriminate E0| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[|nostore L].
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bdx & lsx & rtx & vx & zx & _ & _ & _ & _ & L)];[discriminate E0|].
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x9 & _ & L)]];[discriminate E0|hdr_bad L Hd|nostore L]. }
destruct(guardA _ _ _ _ E3 ltac:(vm_compute;reflexivity))as(-> & NZ).
destruct Cases as[(_ & Rk & _)|(Pos & root & tag & RI)].
{ pose proof(empty_leaf_search c1 z1 tab val1 Tc1 Rk Run1)as V1.
exfalso;refine(NZ(n2w 0)_ eq_refl);unfold x2,x1;lk;rewrite V1;reflexivity. }
destruct RI as(IR & _ & _);destruct IR as(Ar & Cc & S0 & S24 & S40 & S48 & S56 & Tree & Index).
pose proof Tree as(O & Vr & B & Lf).
destruct(lookup_terminal_result c1 z1 tab _ ns root live tag val1 Tc1 S0 S40 S56 O Vr Run1)as(i & -> & Li & Zi).
assert(Ni:i<>n2w 0)by(apply NZ;unfold x2,x1;lk;reflexivity).
destruct Zi as[Zi|Tg];[contradiction|].
assert(Ib:w2n i<=cap)by exact(B i Li).
assert(Lt2:FLOOKUP(locals x2)(strlit "t")=Some(ValWord tab))by(unfold x2,x1,e2;lk;exact T).
assert(Li2:FLOOKUP(locals x2)(strlit "leaf")=Some(ValWord i))by(unfold x2,x1;lk;reflexivity).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bd4 & ls4 & rt4 & val4 & z4 & En4 & Run4 & _ & _ & L)];[discriminate E0|].
assert(C2x:code x2=guest_table)by exact(eq_trans C1 Ce).
destruct(ro_call_frame x2(strlit "memeq")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C2x En4 Run4)as(M4 & G4 & D4 & C4).
set(x4:=set_var(strlit "eq")val4(set_locals(locals x2)z4))in L.
assert(Mx4:memory x4=memory e)by exact(eq_trans M4 M1).
assert(Dx4:memaddrs x4=memaddrs e)by exact(eq_trans D4 D1).
assert(Lt4:FLOOKUP(locals x4)(strlit "t")=Some(ValWord tab))by(unfold x4;lk;exact Lt2).
assert(Li4:FLOOKUP(locals x4)(strlit "leaf")=Some(ValWord i))by(unfold x4;lk;exact Li2).
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x5 & E5 & L)]];[discriminate E0| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[|nostore L].
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(x9 & _ & L)]];[discriminate E0| |nostore L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
unfold leaf_table_slot,gas_cell in S40.
assert(Dm:memaddrs x4(tab+n2w 40)%w)by(rewrite Dx4;exact(proj1 S40)).
assert(Mm:memory x4(tab+n2w 40)%w=Word ns)by(rewrite Mx4;exact(proj2 S40)).
rewrite(s1_addr x4 tab ns i dst Lt4 Li4 Dm Mm D).
apply(arrays_miss tab ns ord cap a _ Ar Ap);left;exists i,8;split;[exact Ib|split;[lia|reflexivity]]. }
assert(X5:x5=x4).
{ refine(ret_if_none x4 x5 _(Seq(panLang.Store(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 40)]);
Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)])(Var Local(strlit "value")))(panLang.Return(panLang.Const(n2w 0))))eq_refl E5). }
subst x5.
assert(V1:v1=ValWord(n2w size)).
{ pose proof(tab_ld e tab _ v1 T Ev1)as V;unfold leaf_table_slot,gas_cell in S0;rewrite(proj2 S0)in V;exact V. }
subst v1.
assert(Sz:size<=60)by(destruct Kw as[[H|[H|[H|H]]]|H];rewrite H;lia).
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bd6 & ls6 & rt6 & val6 & z6 & En6 & Run6 & _ & _ & L)];[discriminate E0|].
assert(C4x:code x4=guest_table)by exact(eq_trans C4 C2x).
destruct(ro_call_frame x4(strlit "htab_first_diff")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C4x En6 Run6)as(M6 & G6 & D6 & C6).
destruct(fd_entry x4 _ _ _ _ _ _ C4x En6)as(-> & Kl).
assert(Kl4:FLOOKUP(locals x4)(strlit "klen")=Some(ValWord(n2w size)))by(unfold x4,x2,x1,e2;lk;reflexivity).
destruct(first_difference_result _ z6 size val6(eq_trans Kl Kl4)ltac:(change(dimword 64)with 18446744073709551616;lia)Run6)as(dw & -> & Dw).
set(x6:=set_var(strlit "d")(ValWord dw)(set_locals(locals x4)z6))in L.
assert(Mx6:memory x6=memory e)by exact(eq_trans M6 Mx4).
assert(Dx6:memaddrs x6=memaddrs e)by exact(eq_trans D6 Dx4).
assert(Lt6:FLOOKUP(locals x6)(strlit "t")=Some(ValWord tab))by(unfold x6;lk;exact Lt4).
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v7 & Ev7 & _ & L)];[discriminate E0|].
pose proof(tab_ld x6 tab _ v7 Lt6 Ev7)as V7;rewrite Mx6 in V7;unfold leaf_table_slot,gas_cell in S40;rewrite(proj2 S40)in V7;subst v7.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v8 & Ev8 & _ & L)];[discriminate E0|].
cbn in Ev8;injection Ev8 as <-.
apply lreach_dec_inv in L;destruct L as[[E0 _]|(v9 & Ev9 & _ & L)];[discriminate E0|].
assert(Lt8:FLOOKUP(locals(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))(strlit "t")=Some(ValWord tab))
by(lk;exact Lt6).
pose proof(tab_ld _ tab _ v9 Lt8 Ev9)as V9;change(memory(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))with(memory x6)in V9.
rewrite Mx6 in V9;unfold leaf_table_slot,gas_cell in S56;rewrite(proj2 S56)in V9;subst v9.
set(xl:=set_var(strlit "n")(Val(Word root))(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xw & Ew & L)]];[discriminate E0| |].
{ exfalso;refine(no_store_reach _ _ _ _ _ _ L);vm_compute;reflexivity. }
assert(Ew':evaluate(insert_loop,xl)=(None,xw))by(rewrite<-Ew;f_equal;f_equal;vm_compute;reflexivity).
assert(Mxl:memory xl=memory e)by exact Mx6.
assert(Dxl:memaddrs xl=memaddrs e)by exact Dx6.
pose proof(ordered_transfer e xl ns _ live tag Mxl Dxl O)as Oxl.
assert(Bits:w2n dw<=w2n(n2w size*n2w 8:word 64)).
{ rewrite word_mul_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Lnl:has_word xl(strlit "nodes")ns)by(unfold has_word,xl;lk;reflexivity).
assert(Ldl:has_word xl(strlit "d")dw)by(unfold has_word,xl,x6;lk;reflexivity).
assert(W0:walk_positions xl live).
{ exists root,(n2w 0);unfold has_word,xl;lk;split;[reflexivity|split;[exact Vr|split;[reflexivity|left;reflexivity]]]. }
destruct(insertion_walk_positions xl xw ns _ live tag dw Oxl Lnl Ldl Bits W0 Ew')as(nw & pw & Lnw & Lvn & Lpw & Lvp).
destruct(wp_keep xl xw(strlit "t")Ew' ltac:(vm_compute;reflexivity))as(Ktw & Fr).
assert(Mw:memory xw=memory e)by(rewrite<-Mxl;exact(f_equal(@memory 64 F)Fr)).
assert(Dw':memaddrs xw=memaddrs e)by(rewrite<-Dxl;exact(f_equal(@memaddrs 64 F)Fr)).
assert(Cxw:code xw=guest_table)by exact(eq_trans(f_equal(@code 64 F)Fr)(eq_trans C6 C4x)).
assert(Gw:FLOOKUP(globals xw)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr")).
{ assert(Gq:globals xw=globals xl)by exact(f_equal(@globals 64 F)Fr);rewrite Gq;change(FLOOKUP(globals z6)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"));rewrite G6.
change(FLOOKUP(globals z4)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"));rewrite G4;exact G1. }
assert(Ttw:FLOOKUP(locals xw)(strlit "t")=Some(ValWord tab))by(rewrite Ktw;unfold xl,x6;lk;exact Lt4).
assert(Vxw:FLOOKUP(locals xw)(strlit "value")=Some(Val value)).
{ rewrite(proj1(wp_keep xl xw(strlit "value")Ew' ltac:(vm_compute;reflexivity)));unfold xl,x6,x4,x2,x1,e2;lk;exact Lv. }
assert(Dxw:FLOOKUP(locals xw)(strlit "d")=Some(ValWord dw)).
{ rewrite(proj1(wp_keep xl xw(strlit "d")Ew' ltac:(vm_compute;reflexivity)));unfold xl,x6;lk;reflexivity. }
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bdl & lsl & rtl & vall & zl & Enl & Runl & _ & _ & L)];[discriminate E0|].
destruct(leaf_value_arg xw bdl lsl rtl Cxw Enl)as(-> & Vl & Tlx).
set(cl:=set_locals lsl(dec_clock xw))in *.
assert(Tcl:has_word cl(strlit "t")tab)by(unfold has_word;rewrite Tlx;exact Ttw).
pose proof(node_ready_transfer e cl _ _ _ _ _ _ _ _ _ _ _ Rd(eq_trans Cxw(eq_sym Ce))Mw Dw' Gw Tcl)as Rdcl.
assert(Mcl:mapped cl)by(split;[exact Cxw|change(memaddrs xw=ordinaryDomain);rewrite Dw';exact(proj2 M)]).
assert(Vcl:FLOOKUP(locals cl)(strlit "value")=Some(Val value))by(rewrite Vl;exact Vxw).
pose proof(pool_transfer e cl _ _ _ _ _ Pool Mw Dw')as Poolcl.
set(xnl:=set_var(strlit "nl")vall(set_locals(locals xw)zl))in L.
apply lreach_deccall_inv in L;destruct L as[[E0 _]|(bdn & lsn & rtn & valn & zn & Enn & Runn & _ & _ & L)];[discriminate E0|].
assert(Cz:code zl=guest_table)by(rewrite(evaluate_code_invariant _ _ _ _ Runl);exact Cxw).
destruct(ni_entry xnl bdn lsn rtn Cz Enn)as(-> & Bit & Tn).
set(c3:=set_locals lsn(dec_clock xnl))in *.
assert(Tc3:has_word c3(strlit "t")tab)by(unfold has_word;rewrite Tn;unfold xnl;lk;exact Ttw).
destruct(leaf_post_ready cl zl r hp pos next live0 slots value vall Rdcl Mcl Vcl Poolcl Bal Nx C2 Sbb Al S8 Runl c3 Cz eq_refl eq_refl eq_refl Tc3)
as((nlw & -> & Nlb) & pos' & free' & next' & Rd3).
assert(Bit':FLOOKUP(locals c3)(strlit "bit")=Some(ValWord dw))by(rewrite Bit;unfold xnl;lk;exact Dxw).
destruct(int_post c3 zn tab _ _ _ _ _ _ _ _ _ hp dw valn Rd3 Bit' Runn)as(idx & nodes' & cap' & -> & Ixb & Le & M40 & Fit' & Cs0).
change(array_capacity(table_arrays_at r))with cap in Le,Nlb,Cs0.
set(xni:=set_var(strlit "ni")(ValWord idx)(set_locals(locals xnl)zn))in L.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(xa & Ea & L)]];[discriminate E0|nostore L|].
destruct(assign_eval _ _ _ _ Ea)as(va & Eva & ->).
assert(Ltni:FLOOKUP(locals xni)(strlit "t")=Some(ValWord tab))by(unfold xni,xnl;lk;exact Ttw).
pose proof(tab_ld xni tab _ va Ltni Eva)as Va;change(memory xni)with(memory zn)in Va;rewrite M40 in Va;subst va.
set(xa:=set_var(strlit "nodes")(Val(Word nodes'))xni)in L.
assert(Ln:FLOOKUP(locals xa)(strlit "nodes")=Some(ValWord nodes'))by(unfold xa;lk;reflexivity).
assert(Lni:FLOOKUP(locals xa)(strlit "ni")=Some(ValWord idx))by(unfold xa,xni;lk;reflexivity).
assert(Lnlf:FLOOKUP(locals xa)(strlit "nl")=Some(ValWord nlw))by(unfold xa,xni,xnl;lk;reflexivity).
assert(Lnn:FLOOKUP(locals xa)(strlit "n")=Some(ValWord nw))by(unfold xa,xni,xnl;lk;exact Lnw).
assert(Lpp:FLOOKUP(locals xa)(strlit "p")=Some(ValWord pw))by(unfold xa,xni,xnl;lk;exact Lpw).
assert(Jn:w2n nw<=cap')by(pose proof(B nw Lvn);lia).
assert(Jp:w2n pw<=cap')by(destruct Lvp as[->|Lv'];[rewrite w2n_n2w;cbn;lia|pose proof(B pw Lv');lia]).
assert(Jl:w2n nlw<=cap')by lia.
assert(Cs:(nodes',cap')=(ns,cap) /\(w2n a+8<=w2n ns \/w2n ns+(cap+1)*32<=w2n a) \/w2n hp<=w2n nodes').
{ destruct Cs0 as[Eq|H];[left;split;[exact Eq|exact(proj1 Ap)]|right;exact H]. }
clear -L Hd D Ln Lni Lnlf Lnn Lpp Ixb Jn Jp Jl Fit' Ah Cs.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y1 & E1 & L)]];[discriminate E0|nfin L Ln Lni Ixb D Fit' Ah Cs|].
destruct(store_locals _ _ _ _ E1)as(Q & _ & _);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y2 & E2 & L)]];[discriminate E0|nfin L Ln Lnlf Jl D Fit' Ah Cs|].
destruct(store_locals _ _ _ _ E2)as(Q & _ & _);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y3 & E3 & L)]];[discriminate E0|nfin L Ln Lnn Jn D Fit' Ah Cs|].
destruct(store_locals _ _ _ _ E3)as(Q & _ & _);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y4 & E4 & L)]];[discriminate E0| |].
{ apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));
(apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y5 & E5 & L)]];[discriminate E0|nfin L Ln Lni Ixb D Fit' Ah Cs|];
destruct(store_locals _ _ _ _ E5)as(Q & _ & _);rewrite<-Q in Ln,Lni;nfin L Ln Lni Ixb D Fit' Ah Cs). }
rewrite<-(kl _ _(strlit "nodes")_ E4 ltac:(vm_compute;reflexivity))in Ln.
rewrite<-(kl _ _(strlit "ni")_ E4 ltac:(vm_compute;reflexivity))in Lni.
rewrite<-(kl _ _(strlit "p")_ E4 ltac:(vm_compute;reflexivity))in Lpp.
apply lreach_seq_inv in L;destruct L as[[E0 _]|[L|(y6 & E6 & L)]];[discriminate E0| |nostore L].
apply lreach_if_inv in L;destruct L as[[E0 _]|(w & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[hdr_bad L Hd|].
apply lreach_if_inv in L;destruct L as[[E0 _]|(w' & _ & L)];[discriminate E0|];destruct(negb(bool_decide(w'=n2w 0)));
nfin L Ln Lpp Jp D Fit' Ah Cs.
Qed.

(* The ten htab_set array stores: leaf.8 on the exists path, then the relinking stores after both allocations. *)
Example set_shape:shkp(fun d=>negb(hdr_de d))(params(strlit "htab_set"))(function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma hs_lookup:FLOOKUP guest_table(strlit "htab_set")=Some(params(strlit "htab_set"),(function_body guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
End Qz1da4.

Module Qz1da5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz117c Qz319 Qz1ad Qz43b Qz434 Qz43c Qz43a Qz431 Qz437 Qz22 Qz2f4 Qz1d Qz17 Qz5 Qz3 Qz7e Qz19d Qz31f Qz1d8e Qz6af Qz9f7 Qz9fa Qz9fd Qzd6c Qz1853 Qz16e9 Qz1da4 Qz1250 Qz1 Qz101c Qz2ff Qz1247 Qz5c4.
Open Scope N_scope.
Local Opaque evaluate.

Definition constructor_binding (p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_new")|_=>false end.
Example constructor_heap_checks:
forallb(excluded_entry constructor_binding Qz43b.writer_family)(functions guestAst)=true /\
forallb(excluded_entry constructor_binding init_only)(functions guestAst)=true /\
excludes_site constructor_binding init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem initialized_authorization_constructor input ctxt s0 k name q s body ls rt rv fin:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (DecCall name One(strlit "htab_new")authorization_table_args q)s ->
Qz7e.entry_call s(strlit "htab_new")authorization_table_args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->
exists tab stop,rv=ValWord tab /\sourceBase<=w2n tab /\created_table fin tab stop 20 24.
Proof.
intros D start At Enter Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct constructor_heap_checks as(W & I & B).
destruct(source_heap_region start s constructor_binding (DecCall name One(strlit "htab_new")authorization_table_args q) M(declaration_base _ _ _ D) W I eq_refl eq_refl B eq_refl At)
as(tab & Ptr & Base & High & Align).
destruct(authorization_table_entry _ _ _ _ (proj1 Ms) Enter)as(-> & K & Cap).
destruct(returned_record_constructor (set_locals ls(dec_clock s))fin tab 20 24 4 rv Ms Ptr Base High Align
ltac:(vm_compute;reflexivity)K Cap Run)as(Id & stop & New).
exists tab,stop;auto.
Qed.

Lemma authorization_table_setter {F}(s:state 64 F) name key value tab lo b ls rt:
mapped s ->sourceBase<=w2n tab ->has_word s name tab ->table_state s lo tab 20 24 ->
Qz7e.entry_call s(strlit "htab_set")[Var Local name;key;value]b ls rt ->
exists hp r,set_ready(set_locals ls(dec_clock s))hp r.
Proof.
intros M Base Tab New Enter.
destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 0%nat (strlit "t")(Var Local name)
(proj1 M) Enter hs_lookup eq_refl eq_refl)as(t & _ & Arg & T).
change(FLOOKUP(locals s)name=Some(ValWord t))in Arg;rewrite Tab in Arg;injection Arg as <-.
destruct New
as(hp & a & Ptr & _ & Lim & Contents & _).
exists hp,({|table_address:=tab;table_bytes:=20;table_lanes:=3;table_arrays_at:=a|}).
split;[exact M|split;[exact T|split;[exact Ptr|split;[exact Lim|]]]].
split;[exact Base|split;[left;left;reflexivity|split;[change(8<=24);lia|]]].
apply(fresh_contents_reusable (set_locals ls(dec_clock s))hp tab 20 24 a).
exact(table_contents_frame s _ hp hp tab 20 24 3 a Contents (N.le_refl _) (access_key_width _ (or_introl eq_refl)) eq_refl eq_refl eq_refl (fun _ _ _ _ _=>eq_refl)).
Qed.

Lemma fresh_authorization_setter {F}(s:state 64 F) name key value tab stop b ls rt:
mapped s ->sourceBase<=w2n tab ->has_word s name tab ->created_table s tab stop 20 24 ->
Qz7e.entry_call s(strlit "htab_set")[Var Local name;key;value]b ls rt ->
exists hp r,set_ready(set_locals ls(dec_clock s))hp r.
Proof.
intros M Base Tab New Enter.
apply(authorization_table_setter s name key value tab (n2w 0) b ls rt M Base Tab);[|exact Enter].
apply(created_state s (n2w 0)tab stop 20 24 New).
change(24<=w2n tab);change(2701131776<=w2n tab)in Base;lia.
Qed.
End Qz1da5.

Module Qz1da6.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.
Import Qzdea Qz6ac Qz6af Qz15bc Qz1553 Qz2f5 Qz6ae Qz9fa Qz50.
Import Parameters SourceSemantics.
Import Qz39b Qz1d8c Qz15cc Qz175c Qz18b7 Qz18b4.

Import Qz1d8e Qz482 Qz484 Qze7a.
Import Qz1c8 Qzdf8 Qz31f Qz1d8f Qz6c4 Qz196 Qz34b.
Import asm.
Import panLang.
Local Opaque evaluate guest_table.
Definition written_tail:prog 64:=match deleg_body with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (DecCall _ _ _ _ q)))=>q|_=>Skip end.
Definition authorization_msg:exp 64:=panLang.Load One(Op Add[Var Global(strlit "ev");Const(n2w 112)]).
Definition authorization_read off:exp 64:=panLang.Load One(Op Add[Var Local(strlit "msg");Const(n2w off)]).
Example written_prefix_shape:deleg_body=
Dec(strlit "msg")One authorization_msg (Dec(strlit "te")One(authorization_read 8)
(Dec(strlit "benv")One(authorization_read 0)(DecCall(strlit "written") One(strlit "htab_new")authorization_table_args written_tail))).
Proof. reflexivity. Qed.
Local Opaque written_tail.

Lemma finished_word_decl {F} root (start s t:state 64 F) key e q raised ret:
reached root start (Dec key One e q)s ->evaluate(Dec key One e q,s)=(preparation_outcome raised ret,t) ->
exists w u,eval s e=Some(ValWord w) /\reached root start q(set_var key(ValWord w)s) /\
evaluate(q,set_var key(ValWord w)s)=(preparation_outcome raised ret,u) /\state_frame t=state_frame u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[x|]eqn:X in E;[|destruct raised;discriminate].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|destruct raised;discriminate].
destruct(shaped_one x(eq_sym Sh))as(w & ->).
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists w,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.

Theorem authorization_written_prefix {F} root (start s t:state 64 F) raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
reached root start deleg_body s ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists hp stop next last te ben,heap_ptr_at s hp /\has_word next(strlit "written")hp /\
created_table next hp stop 20 24 /\scan next /\reached root start written_tail next /\
evaluate(written_tail,next)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last /\
authorization_catalog_names s next /\memaddrs next=memaddrs s /\be next=be s /\gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\
has_word next(strlit "msg")msg /\has_word next(strlit "te")te /\has_word next(strlit "benv")ben /\
forall a,w2n a+8<=w2n hp \/ w2n hp+88<=w2n a ->memory next a=memory s a.
Proof.
intros scan M Gr Own Msg At Run;rewrite written_prefix_shape in At,Run.
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At Run)as(m & u & V & At1 & R1 & F1).
rewrite Msg in V;injection V as <-.
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At1 R1)as(te & v & ReadTe & At2 & R2 & F2).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At2 R2)as(ben & w & ReadBen & At3 & R3 & F3).
destruct(frame_operand_cell _ _ _ _ ReadTe)as(m & Local & Te).
unfold has_word in Local;cbn[set_var set_locals locals]in Local;rewrite FLOOKUP_UPDATE in Local;injection Local as <-.
destruct(frame_operand_cell _ _ _ _ ReadBen)as(m & Local & Ben).
unfold has_word in Local;cbn[set_var set_locals locals]in Local;rewrite !FLOOKUP_UPDATE in Local;injection Local as <-.
match type of R3 with evaluate(_,?x)=_=>set(caller:=x)in * end.
assert(Gc:scan caller)by(exact(registered_scan_same_data s caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M eq_refl eq_refl eq_refl eq_refl Own Gr)).
destruct(authorization_table_binding root start caller w _ written_tail raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns
M Gc Own At3 R3)as(hp & stop & next & last & Ptr & Written & New & G & Vis & End & F4 & Names & Loc & Keep).
exists hp,stop,next,last,te,ben;split;[exact Ptr|split;[exact Written|split;[exact New|split;[exact G|split;[exact Vis|split;[exact End|]]]]]].
split;[now rewrite F1,F2,F3,F4|split;[exact Names|]].
pose proof(reached_domain _ _ _ _ Vis)as Dom;pose proof(reached_domain _ _ _ _ At)as D0.
pose proof(reached_byte_order _ _ _ _ Vis)as Byte;pose proof(reached_byte_order _ _ _ _ At)as B0.
split;[congruence|split;[congruence|split;[exact Te|split;[exact Ben|]]]].
repeat split;try exact Keep;unfold has_word;rewrite Loc by discriminate;unfold caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1da6.

Module Qz1da7.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.
Import Qzdea Qz6ac Qz6af Qz15bc Qz1553 Qz2f5 Qz6ae Qz9fa Qz50.
Import Parameters SourceSemantics.
Import Qz39b Qz1d8c Qz15cc Qz175c Qz18b7 Qz18b4.

Import Qz1d8e Qz482 Qz484 Qze7a.
Import Qz31f Qz1d8f Qz6c4 Qz196 Qz34b.
Import asm.
Import panLang.
Import Qz19b Qz1da6 Qz1d8d Qz481 Qze5 Qz67a Qz67d Qz2a0.
Local Opaque evaluate guest_table.
Definition sender_read:exp 64:=panLang.Load One(Op Add[Var Local(strlit "te");Const(n2w 0)]).
Definition after_sender_insert:prog 64:=match written_tail with Seq _ q=>q|_=>Skip end.
Example written_first_site:written_tail=Seq(first_written_insert sender_read)after_sender_insert.
Proof. reflexivity. Qed.
Local Opaque after_sender_insert.
Local Example setter_safe:evm_safe_callee 12(strlit "htab_set")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma first_insert_finished {F}(s t:state 64 F) e q raised ret:
code s=guest_table ->evaluate(Seq(first_written_insert e)q,s)=(preparation_outcome raised ret,t) ->
exists u,evaluate(first_written_insert e,s)=(None,u) /\evaluate(q,u)=(preparation_outcome raised ret,t).
Proof.
intros C E;destruct raised;[|exact(returning_sequence (first_written_insert e) q s t ret eq_refl E)].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(first_written_insert e,s))as[[r|]u]eqn:B;[|exists u;auto].
injection E as -> _;exfalso;exact(avoids_plain_call _ _ _ (evm_safe_callee_sound 12 _ setter_safe) s u ret C B).
Qed.

Theorem written_sender_prefix {F} root (start s t:state 64 F) raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
reached root start deleg_body s ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists tab stop next last te ben,heap_ptr_at s tab /\heap_ptr_at next stop /\aligned 3 stop /\w2n tab+88<=w2n stop<=w2n heap_limit /\
has_word next(strlit "written")tab /\owned_heap_table next stop tab 20 24 (separated_segments no_segments tab 24) /\scan next /\
reached root start after_sender_insert next /\evaluate(after_sender_insert,next)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last /\
authorization_catalog_names s next /\gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\
has_word next(strlit "msg")msg /\has_word next(strlit "te")te /\has_word next(strlit "benv")ben /\
forall a,w2n a+8<=w2n tab \/ w2n stop<=w2n a ->memory next a=memory s a.
Proof.
intros scan M Gr Own Rd Root Run.
destruct(authorization_written_prefix root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Root Run)
as(tab & stop & gate & last & te & ben & H & Written & New & G & Vis & Tail & Frame & Names & D & B & Tv & Bv & Lm & Lt & Lb & Keep).
assert(Mg:mapped gate).
{ split;[|rewrite D;exact(proj2 M)].
pose proof(reached_code _ _ _ _ Vis)as V;pose proof(reached_code _ _ _ _ Root)as R;pose proof(proj1 M);congruence. }
rewrite written_first_site in Vis,Tail.
destruct(first_insert_finished _ _ _ _ _ _ (proj1 Mg) Tail)as(next & Insert & End).
destruct(first_written_effect _ _ _ _ _ Mg Written New Insert)as(Gl & Loc & Ptr & Ready & Kept).
pose proof New as(Hp & Al & Size & _).
destruct(evaluate_invariants _ _ _ _ Insert)as(D1 & _ & B1 & _).
assert(Old:forall a,w2n a+8<=w2n tab \/ w2n stop<=w2n a ->memory next a=memory s a).
{ intros a Out;rewrite Kept by exact Out;apply Keep;lia. }
assert(Scan:scan next).
{ refine(registered_scan_message_field s next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns tab stop 48
ltac:(lia) ltac:(lia) ltac:(lia) M (proj1 Gr)(proj2 Gr) Own H Ptr Al ltac:(lia) _ (eq_trans D1 D) (eq_trans B1 B) _).
- intros k InK;rewrite Gl;exact(Names k InK).
- intros;apply Old;tauto. }
exists tab,stop,next,last,te,ben;split;[exact H|split;[exact Ptr|split;[exact Al|split;[exact Size|]]]].
assert(Vn:reached root start after_sender_insert next)by(eapply reached_child;[exact Vis|apply seq_right_run;exact Insert]).
assert(NamesEnd:authorization_catalog_names s next)by(intros key I;rewrite Gl;exact(Names key I)).
unfold has_word in *;rewrite Loc;exact(conj Written(conj Ready(conj Scan(conj Vn(conj End(conj Frame(conj NamesEnd(conj Tv(conj Bv(conj Lm(conj Lt(conj Lb Old)))))))))))).
Qed.
End Qz1da7.

Module Qz1da8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Definition sender_setter(p:prog 64):=match p with
|panLang.Call (Some(None,None)) f [Var Local k;panLang.Load One(Op asm.Add[Var Local t;Const off]);Const v]=>
bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "written") &&bool_decide(t=strlit "te") &&
(w2n off=?0) &&(w2n v=?1)
|_=>false end.
Definition sender_callees:=Eval vm_compute in fwd_iter 30(callees deleg_body).
Definition sender_member f:=existsb(fun g=>bool_decide(f=g))sender_callees.
Example sender_scope:
forallb(excluded_entry sender_setter sender_member)(functions guestAst)=true /\
forallb sender_member(callees deleg_body)=true /\
excludes_site sender_setter sender_member after_sender_insert=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma marked_delegation_lexical {F} mark (en s:state 64 F) site:
forallb(excluded_entry mark sender_member)(functions guestAst)=true ->
code en=guest_table ->reached deleg_body en site s ->mark site=true ->lreach deleg_body en site s.
Proof.
intros Closed C Visit Mark;destruct(first_called_scope _ _ _ _ Visit)as[R|(p & u & f & args & bd & ls & sh & L & Call & E & Path)];[exact R|].
pose proof((proj1(forallb_forall _ _))(proj1(proj2 sender_scope)) _ (calls_callees _ _ _ _ (lreach_sub _ _ _ _ L)Call))as Member.
pose proof(lreach_code _ _ _ _ C L)as Cu.
pose proof(excluded_reach mark sender_member Closed bd (set_locals ls(dec_clock u)) _ _ Cu
(excluded_body mark sender_member Closed _ _ _ _ _ _ Cu E Member)Path)as Off;congruence.
Qed.

Lemma reached_written_table input ctxt s0 k en site s xs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deleg_body en ->lreach deleg_body en site s ->calls_here site(strlit "htab_set")xs ->
exists gate tab stop,sourceBase<=w2n tab /\has_word gate(strlit "written")tab /\created_table gate tab stop 20 24 /\
lreach deleg_body en written_tail gate /\lreach written_tail gate site s.
Proof.
intros D start Root R Here.
pose proof(lr0 deleg_body en)as P.
rewrite written_prefix_shape in R.
change(lreach deleg_body en (Dec (strlit "msg") One authorization_msg
(Dec(strlit "te")One(authorization_read 8)(Dec(strlit "benv")One(authorization_read 0)
(DecCall(strlit "written")One(strlit "htab_new")authorization_table_args written_tail)))) en)in P.
do 3 (adv P R Here).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> & _)|(cb & cl & cr & created_value & fin & NewEntry & Run & _ & P1 & R1)];[notsite Here|].
destruct(initialized_authorization_constructor input ctxt s0 k _ _ _ _ _ _ _ _ D
(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ P)) NewEntry Run)as(tab & stop & -> & Base & New).
lazymatch type of R1 with lreach _ ?gate _ _=>exists gate,tab,stop end;split;[exact Base|split;[apply cont_here|split;[exact New|exact(conj P1 R1)]]].
Qed.

Theorem sender_setter_ready input ctxt s0 k en site s xs b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deleg_body en ->reached deleg_body en site s ->sender_setter site=true ->
calls_here site(strlit "htab_set")xs ->Qz7e.entry_call s(strlit "htab_set")xs b ls rt ->
exists hp r,set_ready(set_locals ls(dec_clock s))hp r.
Proof.
intros D start Root Visit Mark Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct sender_scope as(Closed & Children & Tail).
destruct(reached_written_table input ctxt s0 k en site s xs D Root
(marked_delegation_lexical sender_setter en s site Closed(proj1 Me)Visit Mark)Here)
as(gate & tab & stop & Base & Written & New & P1 & R1).
rewrite written_first_site in P1,R1.
destruct(tseq _ _ _ _ _ _ _ P1 R1)as[(-> & _)|[At|(z & Run1 & P2 & R2)]];[discriminate Mark| |].
2:{ pose proof(excluded_reach sender_setter sender_member Closed _ _ _ _ (lreach_code _ _ _ _ (proj1 Me)P2)Tail(lreach_reached _ _ _ _ R2));congruence. }
destruct(lreach_first _ _ _ _ At)as[(-> & ->)|(p & u & L & _)];[|inversion L].
destruct Here as[_ <-].
eapply fresh_authorization_setter;[exact Ms|exact Base|exact Written|exact New|exact Enter].
Qed.
End Qz1da8.

Module Qz1da9.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.
Import Qzdea Qz6ac Qz6af Qz15bc Qz1553 Qz2f5 Qz6ae Qz9fa Qz50.
Import Parameters SourceSemantics.
Import Qz39b Qz1d8c Qz15cc Qz175c Qz18b7 Qz18b4.

Import Qz1d8e Qz482 Qz484 Qze7a.
Import Qz31f Qz1d8f Qz6c4 Qz196 Qz34b.
Import asm.
Import panLang.
Import Qz19b Qz1da6 Qz1d8d Qz481 Qze5 Qz67a Qz67d Qz2a0.
Import extra.
Import Qz1d90 Qz1da7 Qz1853 Qz5c4.
Local Opaque evaluate guest_table.
Definition recipient_read:=authorization_read 32.
Definition recipient_guard:exp 64:=Cmp asm.Equal (Var Local(strlit "vz"))(Const(n2w 0)).
Definition optional_recipient:=If recipient_guard (first_written_insert recipient_read) Skip.
Definition before_set_for:=match after_sender_insert with DecCall _ _ _ _ (Seq _ q)=>q|_=>Skip end.
Definition value_args:=match after_sender_insert with DecCall _ _ _ args _=>args|_=>[] end.
Example recipient_prefix_shape:after_sender_insert=
DecCall(strlit "vz") One(strlit "u256_is_zero")value_args(Seq optional_recipient before_set_for).
Proof. reflexivity. Qed.
Local Opaque before_set_for value_args.
Definition written_frame {F}(s t:state 64 F) (tab:word 64):=
authorization_catalog_names s t /\memaddrs t=memaddrs s /\be t=be s /\
(exists hp top,heap_ptr_at s hp /\heap_ptr_at t top /\w2n hp<=w2n top) /\
forall a,w2n a+8<=w2n tab \/w2n heap_limit<=w2n a ->memory t a=memory s a.
Lemma auth_state_frame {F}(s t:state 64 F) tab:
auth_table_state s tab ->sourceBase<=w2n tab ->
memaddrs t=memaddrs s ->be t=be s ->
(forall h,heap_ptr_at s h ->exists top,heap_ptr_at t top /\aligned 3 top /\w2n h<=w2n top<=w2n heap_limit /\
forall a,w2n a+8<=w2n h ->memory t a=memory s a) ->auth_table_state t tab.
Proof.
intros(h & ar & H & A & Max & Ct & Sep) Base D B Move;destruct(Move h H)as(top & Ptr & Al & Size & Keep).
exists top,ar;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|split;[|exact Sep]]]].
refine(table_contents_frame s t h top tab 20 24 3 ar Ct (proj1 Size) (access_key_width _ (or_introl eq_refl)) eq_refl D B _).
intros b n a Seg In;apply Keep;pose proof(table_contents_segments s h tab 20 24 ar Ct Base ltac:(lia) b n Seg)as(_ & _ & Bound).
unfold contained_word in In;lia.
Qed.
Lemma finished_optional_recipient {F} root(start s t:state 64 F) raised ret tab ptr:
mapped s ->auth_table_state s tab ->has_word s(strlit "written")tab ->(forall v,eval s recipient_read=Some v ->v=ValWord ptr) ->
sourceBase<=w2n ptr ->w2n ptr+27<=w2n tab ->
reached root start (Seq optional_recipient before_set_for)s ->
evaluate(Seq optional_recipient before_set_for,s)=(preparation_outcome raised ret,t) ->
exists v,reached root start before_set_for v /\evaluate(before_set_for,v)=(preparation_outcome raised ret,t) /\
locals v=locals s /\auth_table_state v tab /\written_frame s v tab.
Proof.
intros M State W Read Base Fit At E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(optional_recipient,s))as[[r|]v]eqn:Opt.
{ injection E as -> _;destruct raised.
- exfalso;unfold optional_recipient in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate Opt;destruct(negb _);[|rewrite evaluate_eqn in Opt;discriminate Opt].
exact(avoids_plain_call (strlit "htab_set") [Var Local(strlit "written");recipient_read;Const(n2w 1)] None
(evm_safe_callee_sound 12 (strlit "htab_set") ltac:(vm_compute;reflexivity)) s v ret (proj1 M) Opt).
- exfalso;unfold optional_recipient in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _);[exact(frame_statement_exit (first_written_insert recipient_read) eq_refl s v ret Opt)|rewrite evaluate_eqn in Opt;discriminate]. }
exists v;split;[eapply reached_child;[exact At|apply seq_right_run;exact Opt]|split;[exact E|]].
unfold optional_recipient in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt;destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- assert(Key:eval s recipient_read=Some(ValWord ptr)).
{ destruct(Qz8c.ordinary_call_exit _ _ _ _ _ Opt Logic.I)as(vs & p & ls & rt & rv & mid & Args & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");recipient_read;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s recipient_read)as[a|]eqn:R in Args;[rewrite(Read a R)in R;exact R|discriminate Args]. }
destruct(authorization_table_insert s v tab ptr _ M W Key Base Fit State Opt)as(Sv & G & L & Grow & Keep).
destruct(evaluate_invariants _ _ _ _ Opt)as(D & _ & B & _);exact(conj L(conj Sv(conj G(conj D(conj B(conj Grow Keep)))))).
- rewrite evaluate_eqn in Opt;injection Opt as <-;split;[reflexivity|split;[exact State|]].
destruct State as(h & ar & H & _);split;[intros k In;reflexivity|split;[reflexivity|split;[reflexivity|split;[exists h,h;auto using N.le_refl|intros;reflexivity]]]].
Qed.
End Qz1da9.

Module Qz1daa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Definition recipient_setter(p:prog 64):=match p with
|panLang.Call (Some(None,None)) f [Var Local k;panLang.Load One(Op asm.Add[Var Local t;Const off]);Const v]=>
bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "written") &&bool_decide(t=strlit "msg") &&
(w2n off=?32) &&(w2n v=?1)
|_=>false end.
Example recipient_scope:
forallb(excluded_entry recipient_setter sender_member)(functions guestAst)=true /\
excludes_site recipient_setter sender_member before_set_for=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem recipient_setter_ready input ctxt s0 k en site s xs b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deleg_body en ->reached deleg_body en site s ->recipient_setter site=true ->
calls_here site(strlit "htab_set")xs ->Qz7e.entry_call s(strlit "htab_set")xs b ls rt ->
exists hp r,set_ready(set_locals ls(dec_clock s))hp r.
Proof.
intros D start Root Visit Mark Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct recipient_scope as(Closed & Tail).
destruct(reached_written_table input ctxt s0 k en site s xs D Root
(marked_delegation_lexical recipient_setter en s site Closed(proj1 Me)Visit Mark)Here)
as(gate & tab & stop & Base & Written & New & P & R).
pose proof(path_mapped _ _ _ _ Me(lreach_reached _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[At|(z & Run1 & P2 & R2)]];[discriminate Mark| |].
{ destruct(lreach_first _ _ _ _ At)as[(-> & _)|(? & ? & L & _)];[discriminate Mark|inversion L]. }
destruct(first_written_effect _ _ _ _ _ Mg Written New Run1)as(_ & Loc & Ptr & Owned & _).
pose proof New as(_ & Al & Size & _).
pose proof(owned_auth_state z tab stop Ptr Al (proj2 Size) Base Owned)as State.
pose proof(mapped_preserved _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> & _)|(rd & rl & rr & rv & mid & Call & Read & _ & P3 & R3)];[discriminate Mark|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in *.
destruct Call as(vs & Args & Look & _);rewrite(proj1 Mz)in Look.
pose proof(arithmetic_reader_sound 2 (strlit "u256_is_zero") ltac:(vm_compute;reflexivity) vs rd rl rr Look
(set_locals rl(dec_clock z))mid _ (proj1 Mz) Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom & _ & Byte & _).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:heap_ptr_at cond stop)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
assert(Sc:auth_table_state cond tab).
{ apply(auth_state_frame z cond tab State Base Dom Byte).
intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:has_word cond(strlit "written")tab).
{ unfold cond,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }
destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(-> & _)|[At|(u & _ & P4 & R4)]];[discriminate Mark| |].
2:{ pose proof(excluded_reach recipient_setter sender_member Closed _ _ _ _ (lreach_code _ _ _ _ (proj1 Me)P4)Tail(lreach_reached _ _ _ _ R4));congruence. }
unfold optional_recipient in At.
destruct(tif _ _ _ _ _ _ _ _ (lr0 _ _) At)as[(-> & _)|(w & _ & _ & In)];[discriminate Mark|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(? & ? & L & _)];try solve[inversion L|discriminate Mark].
destruct Here as[_ <-];eapply authorization_table_setter;[exact Ms|exact Base|exact Wc|exact Sc|exact Enter].
Qed.
End Qz1daa.

Module Qz1dab.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.
Import Qzdea Qz6ac Qz6af Qz15bc Qz1553 Qz2f5 Qz6ae Qz9fa Qz50.
Import Parameters SourceSemantics.
Import Qz39b Qz1d8c Qz15cc Qz175c Qz18b7 Qz18b4.

Import Qz1d8e Qz482 Qz484 Qze7a.
Import Qz31f Qz1d8f Qz6c4 Qz196 Qz34b.
Import asm.
Import panLang.
Import Qz19b Qz1da6 Qz1d8d Qz481 Qze5 Qz67a Qz67d Qz2a0.
Import extra.
Import Qz1d90 Qz1da7 Qz1853 Qz5c4.
Import Qz1c8 Qzdf8 Qz1da9 Qz18c6 Qz464.
Local Opaque evaluate guest_table.
Local Example zero_reader:arithmetic_reader 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example zero_safe:evm_safe_callee 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.

Theorem before_second_table {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
ordinary_recipient_cells s msg bs ->reached root start deleg_body s ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists tab gate last te ben,heap_ptr_at s tab /\auth_table_state gate tab /\scan gate /\written_frame s gate tab /\
reached root start before_set_for gate /\evaluate(before_set_for,gate)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last /\
gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\
has_word gate(strlit "written")tab /\has_word gate(strlit "msg")msg /\has_word gate(strlit "te")te /\has_word gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd (ptr & Lower & Upper & _ & Recipient) Root Run.
destruct(written_sender_prefix root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Root Run)
as(tab & stop & gate & outer & te & ben & H & Hp & Al & Size & W & Ready & Sg & Visit & Tail & Frame & Names & Tv & Bv & Lm & Lt & Lb & Keep).
pose proof(proj1(proj1 Gr))as(base & os & fs & ws0 & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(C:code gate=guest_table)by(rewrite(reached_code _ _ _ _ Visit),<-(reached_code _ _ _ _ Root);exact(proj1 M)).
assert(D:memaddrs gate=memaddrs s)by(rewrite(reached_domain _ _ _ _ Visit),(reached_domain _ _ _ _ Root);reflexivity).
assert(B:be gate=be s)by(rewrite(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(owned_auth_state gate tab stop Hp Al (proj2 Size) ltac:(lia) Ready)as State.
rewrite recipient_prefix_shape in Visit,Tail.
destruct(finished_bind_to_frame raised root start gate outer (strlit "vz") One _ _ _ ret C
(evm_safe_callee_sound 2 _ zero_safe) Visit Tail)as(vs & p & ls & rt & val & mid & last & Args & Look & Call & E & Next & RunIf & Finish).
set(v:=set_var(strlit "vz")val(set_locals(locals gate)mid))in *.
rewrite C in Look.
pose proof(arithmetic_reader_sound 2 _ zero_reader vs p ls rt Look (set_locals ls(dec_clock gate))mid _ C E)as Data.
assert(Mem:memory v=memory gate)by(exact(f_equal fst Data)).
assert(Gl:globals v=globals gate)by(exact(f_equal snd Data)).
destruct(evaluate_invariants _ _ _ _ E)as(Dv & _ & Bv' & _).
assert(Mv:mapped v)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E) C)|change(memaddrs mid=ordinaryDomain);rewrite Dv;change(memaddrs gate=ordinaryDomain);rewrite D;exact(proj2 M)]).
assert(Hv:heap_ptr_at v stop)by(unfold heap_ptr_at;rewrite Gl;exact Hp).
assert(Sv:auth_table_state v tab).
{ apply(auth_state_frame gate v tab State ltac:(lia) Dv Bv').
intros h Hh;unfold heap_ptr_at in Hp,Hh;rewrite Hp in Hh;injection Hh as <-.
exists stop;split;[exact Hv|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Loc:forall k,k<>strlit "vz" ->FLOOKUP(locals v)k=FLOOKUP(locals gate)k).
{ intros k Ne;unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Msg:has_word v(strlit "msg")msg)by(unfold has_word;rewrite Loc by discriminate;exact Lm).
assert(Wv:has_word v(strlit "written")tab)by(unfold has_word;rewrite Loc by discriminate;exact W).
assert(Rv:forall z,eval v recipient_read=Some z ->z=ValWord ptr).
{ change(forall z,eval v(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some z ->z=ValWord ptr).
intros z E0;change(match eval v(increment(strlit "msg")(n2w 32))with
|Some(Val(Word a))=>mem_load One a(memaddrs v)(memory v)(structs v)|_=>None end=Some z)in E0.
rewrite(increment_eval _ _ _ _ Msg)in E0;cbn[mem_load mem_load_f]in E0.
cbn[ValWord]in E0;destruct(classical_dec _)in E0;try discriminate E0.
unfold gas_cell in Recipient;rewrite Mem,Keep in E0 by(left;rewrite frame_slot_offset by(pose proof(w2n_lt tab);lia);lia).
rewrite Recipient in E0;injection E0 as <-;reflexivity. }
destruct(finished_optional_recipient root start v last raised ret tab ptr Mv Sv Wv Rv Lower ltac:(lia) Next RunIf)
as(z & At & End & Lz & Sz & Gz & Dz & Bz & (hv & hz & Pv & Pz & Growth) & Kept).
unfold heap_ptr_at in Hv,Pv;rewrite Hv in Pv;injection Pv as <-.
pose proof Sz as(h & ar & Ph & Az & Hz & _);unfold heap_ptr_at in Ph,Pz;rewrite Pz in Ph;injection Ph as <-.
assert(Old:forall a,w2n a+8<=w2n tab \/ w2n heap_limit<=w2n a ->memory z a=memory s a).
{ intros a Out;rewrite Kept by exact Out;rewrite Mem;apply Keep;lia. }
assert(G:authorization_catalog_names s z)by(intros k I;rewrite(Gz k I),Gl;exact(Names k I)).
assert(Dend:memaddrs z=memaddrs s)by(exact(eq_trans Dz(eq_trans Dv D))).
assert(Bend:be z=be s)by(exact(eq_trans Bz(eq_trans Bv' B))).
assert(Scan:scan z).
{ refine(registered_scan_message_field s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns tab hz 48 ltac:(lia) ltac:(lia) ltac:(lia)
M (proj1 Gr)(proj2 Gr) Own H Pz Az ltac:(lia) G Dend Bend _);intros;apply Old;tauto. }
exists tab,z,last,te,ben;split;[exact H|split;[exact Sz|split;[exact Scan|split]]].
- split;[exact G|split;[exact Dend|split;[exact Bend|split;[exists tab,hz;split;[exact H|split;[exact Pz|lia]]|exact Old]]]].
- split;[exact At|split;[exact End|split;[exact(eq_trans Frame Finish)|split;[exact Tv|split;[exact Bv|]]]]].
unfold has_word in *;rewrite Lz;repeat split;rewrite Loc by discriminate;assumption.
Qed.
End Qz1dab.

Module Qz1dac.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.
Import Qzdea Qz6ac Qz6af Qz15bc Qz1553 Qz2f5 Qz6ae Qz9fa Qz50.
Import Parameters SourceSemantics.
Import Qz39b Qz1d8c Qz15cc Qz175c Qz18b7 Qz18b4.

Import Qz1d8e Qz482 Qz484 Qze7a.
Import Qz31f Qz1d8f Qz6c4 Qz196 Qz34b.
Import asm.
Import panLang.
Import Qz19b Qz1da6 Qz1d8d Qz481 Qze5 Qz67a Qz67d Qz2a0.
Import extra.
Import Qz1d90 Qz1da7 Qz1853 Qz5c4.
Import Qz1c8 Qzdf8 Qz1da9 Qz18c6 Qz464.
Import Qz1dab.
Local Opaque evaluate guest_table.
Definition after_set_for:=match before_set_for with DecCall _ _ _ _ q=>q|_=>Skip end.
Example second_binding_shape:before_set_for=DecCall(strlit "set_for")One(strlit "htab_new")authorization_table_args after_set_for.
Proof. reflexivity. Qed.
Local Opaque after_set_for.

Theorem fresh_authorization_pair {F} root(start s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
ordinary_recipient_cells s msg bs ->reached root start deleg_body s ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists written second stop gate last te ben,heap_ptr_at s written /\sourceBase<=w2n written /\w2n written+88<=w2n second /\
table_state_in gate prefix_base written 20 24 second /\created_table gate second stop 20 24 /\scan gate /\written_frame s gate written /\
reached root start after_set_for gate /\evaluate(after_set_for,gate)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last /\
gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\
has_word gate(strlit "written")written /\has_word gate(strlit "set_for")second /\
has_word gate(strlit "msg")msg /\has_word gate(strlit "te")te /\has_word gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd Rec Root Run.
destruct(before_second_table root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec Root Run)
as(tab & gate & outer & te & ben & H & State & Sg & (Names & D & B & Grow & Keep) & At & Tail & Frame & Tv & Bv & W & Lm & Lt & Lb).
assert(Mg:mapped gate).
{ split;[rewrite(reached_code _ _ _ _ At),<-(reached_code _ _ _ _ Root);exact(proj1 M)|rewrite D;exact(proj2 M)]. }
pose proof(proj1(proj1 Gr))as(base & os & fs & ws0 & Ptr & A & Max & BL & TL & MF & Fst & Limit & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct Rec as(ptr & Lower & Upper & _).
assert(Base:sourceBase<=w2n tab)by lia.
rewrite second_binding_shape in At,Tail.
destruct(authorization_table_binding root start gate outer (strlit "set_for") after_set_for raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns
Mg Sg Own At Tail)as(second & stop & z & last & Hp & Sf & New & Sz & Atz & End & Fz & Nz & Loc & Kept).
pose proof New as(Pz & Az & Size & _).
pose proof(state_in_of gate prefix_base tab 20 24 second State Base ltac:(lia) Hp)as Within.
assert(Dz:memaddrs z=memaddrs gate)by(rewrite(reached_domain _ _ _ _ Atz),(reached_domain _ _ _ _ At);reflexivity).
assert(Bz:be z=be gate)by(rewrite(reached_byte_order _ _ _ _ Atz),(reached_byte_order _ _ _ _ At);reflexivity).
assert(Ret:table_state_in z prefix_base tab 20 24 second).
{ refine(state_in_frame gate z _ _ _ _ 3 second Within Base ltac:(lia) (access_key_width _ (or_introl eq_refl)) eq_refl Dz Bz _ _).
- intros h Hh;unfold heap_ptr_at in Hp,Hh;rewrite Hp in Hh;injection Hh as <-;exists stop;split;[exact Pz|split;[exact Az|lia]].
- intros c _ Fit;apply Kept;now left. }
assert(Order:w2n tab+88<=w2n second).
{ destruct Within as(h & ar & _ & _ & _ & Ct & _ & Bound).
exact(Bound tab 88(or_introl(conj eq_refl eq_refl))). }
exists tab,second,stop,z,last,te,ben;split;[exact H|split;[exact Base|split;[exact Order|split;[exact Ret|split;[exact New|split;[exact Sz|split]]]]]].
- split;[intros k I;rewrite(Nz k I);exact(Names k I)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|split]]].
+ exists tab,stop;split;[exact H|split;[exact Pz|lia]].
+ intros a Out;rewrite Kept;[now apply Keep|destruct Out;[left|right];lia].
- split;[exact Atz|split;[exact End|split;[exact(eq_trans Frame Fz)|split;[exact Tv|split;[exact Bv|]]]]].
unfold has_word in *;repeat split;try exact Sf;rewrite Loc by discriminate;assumption.
Qed.
End Qz1dac.

Module Qz1dad.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz117c Qz319 Qz1ad Qz43b Qz434 Qz43c Qz43a Qz431 Qz437 Qz22 Qz2f4 Qz1d Qz17 Qz5 Qz3 Qz7e Qz19d Qz31f Qz1d8e Qz6af Qz9f7 Qz9fa Qz9fd Qzd6c Qz1853 Qz16e9 Qz1da4 Qz1250 Qz1 Qz101c Qz2ff Qz1247 Qz5c4.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1da5 Qz1d91 Qz1d90 Qz1da9 Qz1dac Qz6ac Qz50 Qz162.
Theorem second_constructor_pair input ctxt s0 k s b ls rt rv fin written:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start before_set_for s ->
auth_table_state s written ->sourceBase<=w2n written ->has_word s(strlit "written")written ->
Qz7e.entry_call s(strlit "htab_new")authorization_table_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->
let gate:=set_var(strlit "set_for")rv(set_locals(locals s)fin) in
exists second,rv=ValWord second /\w2n written+88<=w2n second /\authorization_tables gate written second /\
has_word gate(strlit "written")written /\has_word gate(strlit "set_for")second.
Proof.
intros D start At State Base Named Enter Run gate.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
rewrite second_binding_shape in At;destruct constructor_heap_checks as(W & I & B).
destruct(source_heap_region start s constructor_binding (DecCall(strlit "set_for") One(strlit "htab_new")authorization_table_args after_set_for) M(declaration_base _ _ _ D) W I eq_refl eq_refl B eq_refl At)
as(second & Ptr & Base2 & High & Align).
destruct(authorization_table_entry s b ls rt(proj1 Ms)Enter)as(-> & K & Cap).
destruct(returned_record_constructor (set_locals ls(dec_clock s))fin second 20 24 4 rv Ms Ptr Base2 High Align
ltac:(vm_compute;reflexivity)K Cap Run)as(-> & stop & New).
pose proof New as(End & Al & Size & _).
pose proof(state_in_of s prefix_base written 20 24 second State Base ltac:(lia) Ptr)as Within.
assert(Order:w2n written+88<=w2n second).
{ destruct Within as(h & ar & _ & _ & _ & _ & _ & Bound);exact(Bound written 88(or_introl(conj eq_refl eq_refl))). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Old:table_state_in gate prefix_base written 20 24 second).
{ refine(state_in_frame s gate _ _ _ _ 3 second Within Base ltac:(lia) (access_key_width _ (or_introl eq_refl)) eq_refl Dom Byte _ _).
- intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;exists stop;split;[exact End|split;[exact Al|lia]].
- intros cell _ Low;exact(constructor_heap_prefix (set_locals ls(dec_clock s))fin second _ Ms Ptr High Run cell Low). }
exists second;split;[reflexivity|split;[exact Order|split;[exact(authorization_tables_initial gate written second stop Base Order Old New)|]]].
unfold gate,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact Named|reflexivity].
Qed.
End Qz1dad.

Module Qz1dae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Definition recipient_key_below {F}(en:state 64 F):=forall u tab value,
lreach deleg_body en(Seq optional_recipient before_set_for)u ->has_word u(strlit "written")tab ->
eval u recipient_read=Some value ->exists ptr,value=ValWord ptr /\sourceBase<=w2n ptr /\w2n ptr+27<=w2n tab.

Lemma optional_recipient_prefix {F}(s t:state 64 F) tab:
mapped s ->auth_table_state s tab ->has_word s(strlit "written")tab ->
(forall v,eval s recipient_read=Some v ->exists ptr,v=ValWord ptr /\sourceBase<=w2n ptr /\w2n ptr+27<=w2n tab) ->
evaluate(optional_recipient,s)=(None,t) ->has_word t(strlit "written")tab /\auth_table_state t tab.
Proof.
intros M State W Keys Opt;unfold optional_recipient in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- destruct(Qz8c.ordinary_call_exit _ _ _ _ _ Opt Logic.I)as(vs & p & ls & rt & rv & mid & Args & _).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");recipient_read;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s recipient_read)as[v|]eqn:R in Args;[|discriminate Args].
destruct(Keys v R)as(ptr & -> & Lo & Hi).
destruct(authorization_table_insert s t tab ptr _ M W R Lo Hi State Opt)as(Sv & _ & Names & _).
split;[unfold has_word;rewrite Names;exact W|exact Sv].
- rewrite evaluate_eqn in Opt;injection Opt as <-;auto.
Qed.

Theorem reached_local_pair input ctxt s0 k en site s xs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deleg_body en ->lreach deleg_body en site s ->
calls_here site(strlit "htab_set")xs ->sender_setter site=false ->recipient_setter site=false ->
recipient_key_below en ->exists gate written second,
lreach deleg_body en after_set_for gate /\lreach after_set_for gate site s /\
w2n written+88<=w2n second /\authorization_tables gate written second /\
has_word gate(strlit "written")written /\has_word gate(strlit "set_for")second.
Proof.
intros D start Root Lex Here Sender Recipient Keys.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.

destruct(reached_written_table input ctxt s0 k en site s xs D Root
Lex Here)
as(gate & tab & stop & Base & Written & New & P & R).
pose proof(path_mapped _ _ _ _ Me(lreach_reached _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[At|(z & Run1 & P2 & R2)]];[notsite Here| |].
{ destruct(lreach_first _ _ _ _ At)as[(-> & _)|(? & ? & L & _)];[discriminate Sender|inversion L]. }
destruct(first_written_effect _ _ _ _ _ Mg Written New Run1)as(_ & Loc & Ptr & Owned & _).
pose proof New as(_ & Al & Size & _).
pose proof(owned_auth_state z tab stop Ptr Al (proj2 Size) Base Owned)as State.
pose proof(mapped_preserved _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> & _)|(rd & rl & rr & rv & mid & Call & Read & _ & P3 & R3)];[notsite Here|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in *.
destruct Call as(vs & Args & Look & _);rewrite(proj1 Mz)in Look.
pose proof(arithmetic_reader_sound 2 (strlit "u256_is_zero") ltac:(vm_compute;reflexivity) vs rd rl rr Look
(set_locals rl(dec_clock z))mid _ (proj1 Mz) Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom & _ & Byte & _).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:heap_ptr_at cond stop)by(unfold heap_ptr_at;rewrite Gl;exact Ptr).
assert(Sc:auth_table_state cond tab).
{ apply(auth_state_frame z cond tab State Base Dom Byte).
intros h H;unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:has_word cond(strlit "written")tab).
{ unfold cond,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }

destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(-> & _)|[At|(u & Opt & P4 & R4)]];[notsite Here| |].
{ unfold optional_recipient in At;destruct(tif _ _ _ _ _ _ _ _ (lr0 _ _) At)as[(-> & _)|(w & _ & _ & In)];[notsite Here|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(? & ? & L & _)];try solve[inversion L|discriminate Recipient|notsite Here]. }
pose proof(path_mapped _ _ _ _ Me(lreach_reached _ _ _ _ P3))as Mc.
destruct(optional_recipient_prefix cond u tab Mc Sc Wc (fun v E=>Keys cond tab v P3 Wc E) Opt)as(Wu & Su).
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ P4))as Site.
rewrite second_binding_shape in P4,R4.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P4 R4)as[(-> & _)|(body & ls & rt & bound_value & fin & Enter & Run & _ & P5 & R5)];[notsite Here|].
destruct(second_constructor_pair input ctxt s0 k u body ls rt bound_value fin tab D Site Su Base Wu Enter Run)as(second & Id & Order & Pair & First & Second).
eexists;exists tab,second;exact(conj P5(conj R5(conj Order(conj Pair(conj First Second))))).
Qed.
End Qz1dae.

Module Qz1daf.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15f Qz2a0 Qz2f9 Qz162 Qz117c Qz319 Qz4b Qz1ad Qz1 Qz3 Qz5 Qz7e Qz31f Qz19d Qz44 Qz49 Qz3c Qz4d Qz1d Qz63.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qz1c7c Qz46 Qz6c7 Qz2b7 Qz2f0 Qz97e Qz22 Qz1a2 Qz12c7.
Local Opaque guestAst guest_table.


Import lemmas.
Import Qz1c87 Qz117d Qz1c88 Qz1c84 Qz5e4 Qz1a3 Qz100d Qz1247 Qz1686 Qz1684 Qz16db Qz16dc.

Import Qz1c89 Qz1c8a Qz1c8b Qz1c86 Qz6c5 Qz6c8 Qz6b7 Qz6b8 Qz6ba Qz2ff Qz2bf Qz437 Qz6c2 Qz6c4 Qz17.

Import Qz1c8c Qz1c8f Qz1c85.

Import Qz1c90 Qz16e4 Qz101c Qz16b1.

Import Qzdd6 Qz1418 Qzdd7 Qzdd9 Qzd83 Qzdd8 Qz16ea Qzd57.
Local Opaque evaluate guest_table guestAst.

Import Qz1c91 Qz93 Qz162a Qz159 Qz17e Qz191 Qz464 Qz196 Qzdde Qz162d.
Definition journal_suffix del:=Dec(strlit "klen")One journal_key_length(copied_key_before(journal_record_for del)).
Lemma journal_suffix_store {F}(en u:state 64 F) del hp log count tab x y addr de dv dst v:
code en=guest_table ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord count) ->
w2n count<journal_capacity ->w2n log+journal_bytes<=w2n addr ->
has_word en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(journal_suffix del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
misses_words addr dst(flatten v).
Proof.
intros C Hp Hi J N Room Fit T Old L Dest Value.
apply lreach_dec_inv in L;destruct L as[[Eq _]|(vv & Read & Sh & L)];[discriminate Eq|].
destruct(shape_word vv(eq_sym Sh))as[bytes ->].
set(e:=set_var(strlit "klen")(ValWord bytes)en)in *.
apply lreach_deccall_inv in L;destruct L as[[Eq _]|(pc & ls & rt & val & z & Entry & Alloc & Sh1 & Got & L)];[discriminate Eq|].
destruct Entry as(vs & Av & Look & Tick).
assert(Klen:has_word e(strlit "klen")bytes)by apply bind_same.
cbn[extra.OPT_MMAP eval]in Av;rewrite Klen in Av;injection Av as <-.
change(code e=guest_table)in C;unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st z bytes val C eq_refl Alloc)
as(base & Ptr & Bound & Limit & -> & Mem & G)end.
change(heap_ptr_at en base)in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-;specialize(Bound Hi).
set(a:=set_var(strlit "kc")(ValWord hp)(set_locals(locals e)z))in *.
apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(after & Copy & L)]];[discriminate Eq|sfree L|].
assert(K:has_word a(strlit "kc")hp)by apply bind_same.
assert(B:has_word a(strlit "klen")bytes)by(unfold a,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Klen).
assert(Ca:code a=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) C)).
destruct(Qz15f.copy_call_range a after (Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))
hp(w2n bytes) Ca K ltac:(rewrite n2w_w2n;exact B)
ltac:(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)
ltac:(pose proof(w2n_lt(heap_next hp bytes));lia) Copy)as(Loc & _).
assert(Gl:globals after=globals a)by exact(globals_check_sound _ copy_globals_env journal_key_copy_call eq_refl a after _ Ca Copy).
change(globals a=globals en |+(strlit "heap_ptr",ValWord(heap_next hp bytes)))in G.
apply(lexical_journal_record after u del log count tab hp x y addr de dv dst v);try assumption.
- rewrite Gl,G,FLOOKUP_UPDATE;exact J.
- rewrite Gl,G,FLOOKUP_UPDATE;exact N.
- unfold has_word;rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T.
- unfold has_word;rewrite Loc;exact K.
- rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Old.
Qed.
End Qz1daf.

Module Qz1db0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qzd59 Qz3 Qz2f5 Qz2f4 Qz46b Qz43b Qz99a Qzd57 Qz99b Qz431 Qz43a Qz17 Qz43c Qz19d Qz7e Qz5 Qz117c Qz1d Qz434 Qz162 Qz4b.

Open Scope N_scope.

Local Definition journal_entry_mark (p:prog 64):bool:=
match p with
| DecCall k _ f _ _=>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
| _=>false
end.

Local Definition remove_journal_callers allowed:=
filter(fun d=>cut_entry tail_marker journal_entry_mark (fun f=>
existsb(fun e=>bool_decide(f=fst e))allowed)d)allowed.

Local Fixpoint before_journal_functions fuel allowed:=
match fuel with O=>allowed | S n=>before_journal_functions n(remove_journal_callers allowed) end.

Local Definition before_journal_names:=Eval vm_compute in
List.map fst(before_journal_functions 12 (filter(fun d=>safe_before_init(fst d))(functions guestAst))).
Local Definition before_journal_name f:=existsb(fun n=>bool_decide(f=n))before_journal_names.

Local Example journal_entry_checks:
forallb(excluded_entry journal_entry_mark Qz43b.writer_family)(functions guestAst)=true /\
forallb(excluded_entry journal_entry_mark init_only)(functions guestAst)=true /\
excludes_site journal_entry_mark init_only first_initializer=true /\
forallb(cut_entry tail_marker journal_entry_mark before_journal_name)(functions guestAst)=true /\
before_cut tail_marker journal_entry_mark before_journal_name Qz1d.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example journal_bodies_marked:
journal_entry_mark(function_body guestFn_jset)=true /\
journal_entry_mark(function_body guestFn_jdel)=true /\
before_cut tail_marker journal_entry_mark before_journal_name(function_body guestFn_jset)=false /\
before_cut tail_marker journal_entry_mark before_journal_name(function_body guestFn_jdel)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guest_table guestAst.

Theorem reached_journal_entry_layout {F}(start s:state 64 F) body:
mapped start ->base_addr start=n2w sourceBase ->
(body=function_body guestFn_jset \/body=function_body guestFn_jdel) ->
reached Qz1d.entry_call start body s ->
exists hp log,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\
w2n log+journal_bytes<=w2n heap_limit /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)).
Proof.
intros Map Base Kind At.
destruct journal_bodies_marked as(SetMarked & DeleteMarked & SetCut & DeleteCut).
destruct journal_entry_checks as(Writers & Init & First & Closed & Good).
assert(Mark:journal_entry_mark body=true)by(destruct Kind as[->| ->];assumption).
assert(Bad:before_cut tail_marker journal_entry_mark before_journal_name body=false)
by(destruct Kind as[->| ->];assumption).
destruct(source_heap_region start s journal_entry_mark body Map Base Writers Init
eq_refl eq_refl First Mark At)as(hp & Heap & _ & Hi & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 Map)Good Bad At)
as(q & st & Q & Prefix & Suffix).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 Map)Prefix Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_tail_journal start st Map Base Prefix)
as(buf & log & stop & (_ & J & Cap & _) & _ & Bounds).
pose proof(path_code _ _ (proj1 Map)_ _ Prefix)as Code.
assert(Keep:forall key,fixed_journal_global key ->FLOOKUP(globals s)key=FLOOKUP(globals st)key).
{ intros key [Stable All];exact(proj2(reached_keeps_key _ _ All _ _ _ _ Code Stable Suffix)). }
destruct journal_globals_fixed as[J0 C0].
exists hp,log;rewrite(Keep _ J0),(Keep _ C0);repeat(first[assumption|split]);lia.
Qed.
End Qz1db0.

Module Qz1db1.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15f Qz2a0 Qz2f9 Qz162 Qz117c Qz319 Qz4b Qz1ad Qz1 Qz3 Qz5 Qz7e Qz31f Qz19d Qz44 Qz49 Qz3c Qz4d Qz1d Qz63.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qz1c7c Qz46 Qz6c7 Qz2b7 Qz2f0 Qz97e Qz22 Qz1a2 Qz12c7.
Local Opaque guestAst guest_table.


Import lemmas.
Import Qz1c87 Qz117d Qz1c88 Qz1c84 Qz5e4 Qz1a3 Qz100d Qz1247 Qz1686 Qz1684 Qz16db Qz16dc.

Import Qz1c89 Qz1c8a Qz1c8b Qz1c86 Qz6c5 Qz6c8 Qz6b7 Qz6b8 Qz6ba Qz2ff Qz2bf Qz437 Qz6c2 Qz6c4 Qz17.

Import Qz1c8c Qz1c8f Qz1c85.

Import Qz1c90 Qz16e4 Qz101c Qz16b1.

Import Qzdd6 Qz1418 Qzdd7 Qzdd9 Qzd83 Qzdd8 Qz16ea Qzd57.
Local Opaque evaluate guest_table guestAst.

Import Qz1c91 Qz93 Qz162a Qz191 Qz464 Qz196 Qzdde Qz162d.

Import Qz1daf Qz1db0.
Definition journal_root (del:bool):=function_body(if del then guestFn_jdel else guestFn_jset).
Definition journal_guard_for (del:bool):=if del then delete_guard else journal_guard.
Definition journal_guarded del:=Seq(journal_guard_for del)(journal_suffix del).
Definition after_old (del:bool):=if del then Seq delete_if_missing(journal_guarded true) else journal_guarded false.

Lemma journal_guard_store {F}(en u:state 64 F) del hp log tab x y addr de dv dst v:
code en=guest_table ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n log+journal_bytes<=w2n addr ->has_word en(strlit "t")tab ->
FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(journal_guarded del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
misses_words addr dst(flatten v).
Proof.
intros C Hp Hi J Cap Fit T Old L Dest Value.
apply lreach_seq_inv in L;destruct L as[[Eq _]|[L|(after & Guard & L)]];[discriminate Eq|destruct del;sfree L|].
assert(Gr:after=en /\exists n,FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity).
{ destruct del;[exact(deletion_guard_has_room _ _ _ C Cap Guard)|exact(guard_has_room _ _ _ C Cap Guard)]. }
destruct Gr as(-> & n & N & Room).
exact(journal_suffix_store en u del hp log n tab x y addr de dv dst v C Hp Hi J N Room Fit T Old L Dest Value).
Qed.

Lemma present_delete_skip {F}(s t:state 64 F):evaluate(delete_if_missing,s)=(None,t) ->t=s.
Proof.
intros G;rewrite evaluate_eqn in G;cbn [delete_if_missing evaluate_body]in G;
destruct(eval s no_old_leaf)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G;
[rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G;discriminate G|rewrite evaluate_eqn in G;now injection G].
Qed.
Theorem initialized_journal_store input ctxt s0 k del en u tab addr de dv dst v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(journal_root del)en ->has_word en(strlit "t")tab ->scratchStart<=w2n addr ->
lreach(journal_root del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
misses_words addr dst(flatten v).
Proof.
intros D start Origin T High L Dest Value.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz22.declaration_domain _ _ _ D)).
pose proof(path_code _ _ (proj1 M) _ _ Origin)as C.
destruct(reached_journal_entry_layout start en (journal_root del) M (declaration_base _ _ _ D)
ltac:(destruct del;[right|left];reflexivity) Origin)as(hp & log & Hp & Hi & Log & J & Cap).
assert(Form:journal_root del=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "t");Var Local(strlit "key")](after_old del))by(destruct del;reflexivity).
rewrite Form in L;apply lreach_deccall_inv in L;destruct L as[[Eq _]|(pc & ls & rt & val & z & Entry & Get & Sh & Got & L)];[discriminate Eq|].
destruct(shaped_pair val Sh)as(x & y & ->).
destruct Entry as(vs & Av & Look & Tick);rewrite C in Look.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(arithmetic_reader_sound 8(strlit "htab_get")
ltac:(vm_compute;reflexivity) vs pc ls rt Look st z _ C Get)as Data end.
injection Data as Mem Gl;change(globals z=globals en)in Gl.
set(a:=set_var(strlit "old")(panSem.RStruct[ValWord x;ValWord y])(set_locals(locals en)z))in *.
assert(Lex:lreach(journal_guarded del)a(Store de dv)u).
{ destruct del;[|exact L]. unfold after_old in L;apply lreach_seq_inv in L.
destruct L as[[Eq _]|[L|(st & Skip & L)]];[discriminate Eq|sfree L|rewrite(present_delete_skip _ _ Skip)in L;exact L]. }
apply(journal_guard_store a u del hp log tab x y addr de dv dst v);try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Get) C).
- unfold heap_ptr_at;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl;exact Hp.
- change(FLOOKUP(globals z)(strlit "journal")=Some(ValWord log));rewrite Gl;exact J.
- change(FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)));rewrite Gl;exact Cap.
- change(w2n log+journal_bytes<=scratchStart)in Log;lia.
- unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1db1.

Module Qz1db2.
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
Import Qz17 Qz7f Qz183 Qz161 Qz68b Qz19d Qz49 Qz63 Qz46 Qz51 Qz464 Qz123 Qz3 Qz5 Qz689 Qz159 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz7e Qz1d Qz1a3 Qz6aa Qz465 Qz461 Qz50 Qz3e Qz8c Qz9ff.
Import Qzd84 Qz684 Qz131 Qzdd5 Qz191 Qz9b4 Qz1a2 Qz2a0 Qz49 Qz4be.
Import Qz682 Qzd57 Qz39b Qz46 Qz4b Qz4d.
Import Qzdd6 Qz1c91 Qz1418 Qzdd7 Qz1daf Qzdd9 Qz1db1 Qz1db0 Qz100d Qz1684 Qz1247 Qz101c Qz100e Qz1c80 Qz31f.

(* Execute only the record stores preceding the selected publication call. *)
Lemma reached_journal_stores {F}(s u:state 64 F)fields tail slot site f args:
(forall off e,List.In(off,e)fields ->off+8<=32) ->w2n slot+32<=dimword 64 ->
has_word s(strlit "r")slot ->
(forall (v:state 64 F) off e,locals v=locals s ->List.In(off,e)fields ->exists w,eval v e=Some(Val w)) ->
lreach(journal_store_list fields tail)s site u ->calls_here site f args ->
exists z,lreach tail z site u /\locals z=locals s /\globals z=globals s /\
memaddrs z=memaddrs s /\be z=be s /\writes_within(journal_record_cells slot)(memory s)(memory z).
Proof.
revert s;induction fields as[|[off e] fs IH];intros s Sizes Bound R Types Path Here.
- exists s;repeat split;try assumption;try reflexivity.
- cbn[journal_store_list fold_right]in Path.
apply lreach_seq_inv in Path;destruct Path as[[-> _]|[L|(v & Write & Tail)]];[contradiction| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Bad;contradiction. }
destruct(Types s off e eq_refl(or_introl eq_refl))as(w & Scalar).
pose proof(journal_address_eval s slot off R)as Addr.
pose proof(stored_scalar _ _ _ _ _ _ Addr Scalar Write)as(_ & _ & Away).
assert(Same:locals v=locals s /\globals v=globals s).
{ rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Addr,Scalar in Write;cbn[ValWord flatten mem_stores]in Write;
unfold mem_store in Write;destruct(classical_dec _)in Write;[injection Write as <-;auto|discriminate Write]. }
destruct Same as(L & G);destruct(evaluate_invariants _ _ _ _ Write)as(D & _ & B & _).
destruct(IH v (fun k x H=>Sizes k x(or_intror H)) Bound ltac:(unfold has_word;rewrite L;exact R)
(fun z k x Lv H=>Types z k x(eq_trans Lv L)(or_intror H)) Tail Here)as(z & At & Lz & Gz & Dz & Bz & Wz).
exists z;split;[exact At|split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]]].
intros a Out;rewrite(Wz a Out);apply Away;intros ->;apply Out;unfold journal_record_cells;specialize(Sizes off e(or_introl eq_refl));rewrite frame_slot_offset by lia;lia.
Qed.

Import Qz940.
Definition publication(del:bool):=if del then publish_delete else publish_journal.
Definition mutation_name(del:bool):=if del then strlit "htab_del" else strlit "htab_set".
Definition mutation_args(del:bool):list(exp 64):=
[Var Local(strlit "t");Var Local(strlit "key")]++(if del then []else[Var Local(strlit "value")]).
Lemma publication_call {F}(s u:state 64 F) del site f args:
lreach(publication del)s site u ->calls_here site f args ->
f=mutation_name del /\args=mutation_args del /\memory u=memory s /\locals u=locals s /\
FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros Path Here.
change(lreach(Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(mutation_name del)(mutation_args del))(panLang.Return(Const(n2w 0)))))s site u)in Path
|| (destruct del;cbn[publication publish_delete publish_journal]in Path).
all:apply lreach_seq_inv in Path;destruct Path as[[-> _]|[L|(v & Step & Path)]];try contradiction;
try solve[pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Bad;contradiction].
all:destruct(global_assign_effect _ _ _ _ Step)as(val & _ & ->);
apply lreach_seq_inv in Path;destruct Path as[[-> _]|[L|(v & _ & L)]];try contradiction;
try solve[pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Bad;contradiction].
all:destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(? & ? & Edge & _)];[|inversion Edge];
destruct Here as[<- <-];cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;repeat split;reflexivity.
Qed.

Lemma reached_journal_record {F}(s u:state 64 F)del log n tab key x y site f args:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word s(strlit "t")tab ->has_word s(strlit "kc")key ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(journal_record_for del)s site u ->calls_here site f args ->
f=mutation_name del /\args=mutation_args del /\has_word u(strlit "t")tab /\
FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\
writes_within(fun a=>w2n log<=w2n a<w2n log+journal_bytes)(memory s)(memory u).
Proof.
intros J N Room Fit T K O Path Here.
destruct(journal_slot_range log n Room Fit)as(Pos & End).
set(slot:=journal_slot log n)in *.
set(fields:=if del then delete_fields else journal_fields).
assert(Form:journal_record_for del=Dec(strlit "r")One journal_slot_exp(journal_store_list fields(publication del)))
by(destruct del;reflexivity).
rewrite Form in Path;apply lreach_dec_inv in Path;destruct Path as[[-> _]|(v & Read & _ & Path)];[contradiction|].
rewrite(journal_slot_eval s log n J N)in Read;injection Read as <-.
set(en:=set_var(strlit "r")(ValWord slot)s)in *.
assert(Sizes:forall off e,List.In(off,e)fields ->off+8<=32)
by(unfold fields;destruct del;intros off e [Q|[Q|[Q|[Q|[]]]]];injection Q as <- <-;lia).
assert(Types:forall(z:state 64 F)off e,locals z=locals en ->List.In(off,e)fields ->exists w,eval z e=Some(Val w)).
{ unfold fields;destruct del;intros z i e L [[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]]];
cbn[eval];rewrite ?L;unfold en;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;
first[eexists;exact T|eexists;exact K|rewrite O;eexists;reflexivity|eexists;reflexivity]. }
destruct(reached_journal_stores en u fields(publication del)slot site f args Sizes ltac:(lia)
ltac:(apply bind_same)Types Path Here)as(z & At & L & G & _ & _ & W).
destruct(publication_call z u del site f args At Here)as(-> & -> & Mem & Loc & Hp).
split;[reflexivity|split;[reflexivity|split;[|split]]].
- unfold has_word;rewrite Loc,L;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
- rewrite Hp,G;reflexivity.
- intros a Out;rewrite Mem;apply(W a);unfold journal_record_cells;lia.
Qed.
End Qz1db2.

Module Qz1db3.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15f Qz2a0 Qz2f9 Qz162 Qz117c Qz319 Qz4b Qz1ad Qz1 Qz3 Qz5 Qz7e Qz31f Qz19d Qz44 Qz49 Qz3c Qz4d Qz1d Qz63.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qz1c7c Qz46 Qz6c7 Qz2b7 Qz2f0 Qz97e Qz22 Qz1a2 Qz12c7.
Local Opaque guestAst guest_table.


Import lemmas.
Import Qz1c87 Qz117d Qz1c88 Qz1c84 Qz5e4 Qz1a3 Qz100d Qz1247 Qz1686 Qz1684 Qz16db Qz16dc.

Import Qz1c89 Qz1c8a Qz1c8b Qz1c86 Qz6c5 Qz6c8 Qz6b7 Qz6b8 Qz6ba Qz2ff Qz2bf Qz437 Qz6c2 Qz6c4 Qz17.

Import Qz1c8c Qz1c8f Qz1c85.

Import Qz1c90 Qz16e4 Qz101c Qz16b1.

Import Qzdd6 Qz1418 Qzdd7 Qzdd9 Qzd83 Qzdd8 Qz16ea Qzd57.
Local Opaque evaluate guest_table guestAst.

Import Qz1c91 Qz93 Qz162a Qz159 Qz17e Qz191 Qz464 Qz196 Qzdde Qz162d.
Import Qz1db2 Qz1daf Qz1db1 Qz1db0 Qz101c Qz100e.

Definition mutation_frame {F}(en u:state 64 F)hp log tab del f args:=
f=mutation_name del /\args=mutation_args del /\has_word u(strlit "t")tab /\
exists next,heap_ptr_at u next /\w2n hp<=w2n next<=w2n heap_limit /\journal_write_frame en u hp next log.

Lemma suffix_mutation_frame {F}(en u:state 64 F)del hp log count tab x y site f args:
code en=guest_table ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord count) ->
w2n count<journal_capacity ->w2n log+journal_bytes<=dimword 64 ->
has_word en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->
lreach(journal_suffix del)en site u ->calls_here site f args ->(f=strlit "htab_set" \/f=strlit "htab_del") ->
mutation_frame en u hp log tab del f args.
Proof.
intros C Hp Hi J N Room Fit T Old L Here Kind.
apply lreach_dec_inv in L;destruct L as[[-> _]|(vv & Read & Sh & L)];[contradiction|].
destruct(shape_word vv(eq_sym Sh))as[bytes ->].
set(e:=set_var(strlit "klen")(ValWord bytes)en)in *.
apply lreach_deccall_inv in L;destruct L as[[-> _]|(pc & ls & rt & val & z & Entry & Alloc & Sh1 & Got & L)];[destruct Here as[<- _];destruct Kind as[Bad|Bad];discriminate Bad|].
destruct Entry as(vs & Av & Look & Tick).
assert(Klen:has_word e(strlit "klen")bytes)by apply bind_same.
cbn[extra.OPT_MMAP eval]in Av;rewrite Klen in Av;injection Av as <-.
change(code e=guest_table)in C;unfold lookup_code in Look;rewrite C,alloc_lookup_fields in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st z bytes val C eq_refl Alloc)
as(base & Ptr & Bound & Limit & -> & Mem & G)end.
change(heap_ptr_at en base)in Ptr;unfold heap_ptr_at in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as <-;specialize(Bound Hi).
set(a:=set_var(strlit "kc")(ValWord hp)(set_locals(locals e)z))in *.
apply lreach_seq_inv in L;destruct L as[[-> _]|[L|(after & Copy & L)]];[contradiction| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Inv;
destruct Kind as[->| ->];cbv in Inv;contradiction. }
assert(K:has_word a(strlit "kc")hp)by apply bind_same.
assert(B:has_word a(strlit "klen")bytes)by(unfold a,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Klen).
assert(Ca:code a=guest_table)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc) C)).
destruct(Qz15f.copy_call_range a after (Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))
hp(w2n bytes) Ca K ltac:(rewrite n2w_w2n;exact B)
ltac:(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)
ltac:(pose proof(w2n_lt(heap_next hp bytes));lia) Copy)as(Loc & CopyFrame).
assert(Gl:globals after=globals a)by exact(globals_check_sound _ copy_globals_env journal_key_copy_call eq_refl a after _ Ca Copy).
change(globals a=globals en |+(strlit "heap_ptr",ValWord(heap_next hp bytes)))in G.

assert(Ja:FLOOKUP(globals after)(strlit "journal")=Some(ValWord log))by(rewrite Gl,G,FLOOKUP_UPDATE;exact J).
assert(Na:FLOOKUP(globals after)(strlit "journal_n")=Some(ValWord count))by(rewrite Gl,G,FLOOKUP_UPDATE;exact N).
assert(Ta:has_word after(strlit "t")tab)by(unfold has_word;rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ka:has_word after(strlit "kc")hp)by(unfold has_word;rewrite Loc;exact K).
assert(Oa:FLOOKUP(locals after)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))
by(rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Old).
destruct(reached_journal_record after u del log count tab hp x y site f args Ja Na Room Fit Ta Ka Oa L Here)
as(-> & -> & Tu & Hu & W).
split;[reflexivity|split;[reflexivity|split;[exact Tu|]]].
exists(heap_next hp bytes);split;[unfold heap_ptr_at;rewrite Hu,Gl,G,FLOOKUP_UPDATE;reflexivity|split;[lia|]].
intros addr Outside Away;rewrite(W addr Away);rewrite(CopyFrame addr)by(destruct Outside;[left|right];lia).
change(memory z addr=memory en addr);now rewrite Mem.
Qed.

Import Qz17f5 Qz2f4 Qz431.
Definition update_marker(p:prog 64):=match p with
|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")|_=>false end.
Definition journal_children:=Eval vm_compute in fwd_iter 24(callees(journal_root false)++callees(journal_root true)).
Definition journal_child f:=existsb(fun k=>bool_decide(f=k))journal_children.
Example journal_child_checks:
forallb(excluded_entry update_marker journal_child)(functions guestAst)=true /\
forall del,forallb journal_child(callees(journal_root del))=true.
Proof. split;[vm_compute;reflexivity|destruct del;vm_compute;reflexivity]. Qed.

Theorem journal_mutation_frame {F}(en u:state 64 F)del hp log tab site f args:
code en=guest_table ->heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) ->
w2n log+journal_bytes<=dimword 64 ->has_word en(strlit "t")tab ->
reached(journal_root del)en site u ->calls_here site f args ->(f=strlit "htab_set" \/f=strlit "htab_del") ->
mutation_frame en u hp log tab del f args.
Proof.
intros C Hp Hi J Cap Fit T Visit Here Kind.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & g & xs & body & ls & rt & Lex & Call & Entry & Path)].
2:{ destruct journal_child_checks as(Closed & Children).
pose proof((proj1(forallb_forall _ _))(Children del) _ (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Call))as Child.
pose proof(lreach_code _ _ _ _ C Lex)as Cs.
pose proof(excluded_reach update_marker journal_child Closed body (set_locals ls(dec_clock st)) _ _ Cs
(excluded_body update_marker journal_child Closed _ _ _ _ _ _ Cs Entry Child)Path)as Off.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];
change(bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")=false)in Off;
assert(On:bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")=true)by(apply bool_decide_spec;exact Kind);congruence. }
assert(Form:journal_root del=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get")
[Var Local(strlit "t");Var Local(strlit "key")](after_old del))by(destruct del;reflexivity).
rewrite Form in L;apply lreach_deccall_inv in L;destruct L as[[-> _]|(pc & ls & rt & val & z & Entry & Get & Sh & Got & L)];
[destruct Here as[<- _];destruct Kind as[Bad|Bad];discriminate Bad|].
destruct(shaped_pair val Sh)as(x & y & ->).
destruct Entry as(vs & Av & Look & Tick);rewrite C in Look.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(arithmetic_reader_sound 8(strlit "htab_get")
ltac:(vm_compute;reflexivity) vs pc ls rt Look st z _ C Get)as Data end.
injection Data as Mem Gl;change(globals z=globals en)in Gl.
set(a:=set_var(strlit "old")(panSem.RStruct[ValWord x;ValWord y])(set_locals(locals en)z))in *.

assert(Guard:lreach(journal_guarded del)a site u).
{ destruct del;[|exact L]. unfold after_old in L;apply lreach_seq_inv in L.
destruct L as[[-> _]|[L|(st & Skip & L)]];[contradiction| |rewrite(present_delete_skip _ _ Skip)in L;exact L].
pose proof(allcalls_reach _ _ _ _ _ _ L Here)as Bad;destruct Kind as[->| ->];cbv in Bad;contradiction. }
apply lreach_seq_inv in Guard;destruct Guard as[[-> _]|[Cut|(st & Check & Cut)]];[contradiction| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ Cut Here)as Bad;destruct Kind as[->| ->];destruct del;cbv in Bad;contradiction. }
assert(Ca:code a=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get) C).
assert(CapA:FLOOKUP(globals a)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(unfold a;cbn[set_var set_locals globals];rewrite Gl;exact Cap).
assert(Gr:st=a /\exists n,FLOOKUP(globals a)(strlit "journal_n")=Some(ValWord n) /\w2n n<journal_capacity).
{ destruct del;[exact(deletion_guard_has_room _ _ _ Ca CapA Check)|exact(guard_has_room _ _ _ Ca CapA Check)]. }
destruct Gr as(-> & n & N & Room).
assert(Ha:heap_ptr_at a hp)by(unfold heap_ptr_at;unfold a;cbn[set_var set_locals globals];rewrite Gl;exact Hp).
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by(unfold a;cbn[set_var set_locals globals];rewrite Gl;exact J).
assert(Ta:has_word a(strlit "t")tab)by(unfold a,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(suffix_mutation_frame a u del hp log n tab x y site f args Ca Ha Hi Ja N Room Fit Ta
ltac:(unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) Cut Here Kind)
as(-> & -> & Tu & next & Ptr & Bound & Frame).
split;[reflexivity|split;[reflexivity|split;[exact Tu|]]];exists next;split;[exact Ptr|split;[exact Bound|]].
intros addr Outside Away;rewrite(Frame addr Outside Away);change(memory z addr=memory en addr);now rewrite Mem.
Qed.
End Qz1db3.

Module Qz1db4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5e6 Qz5 Qz3 Qz7e Qz19d Qz1d Qz1a3 Qz46c Qz2f4 Qz46b Qz5e3 Qz43b Qz43c Qz4a Qz431 Qz4b Qz17 Qz31f Qz1a2 Qz1 Qz63 Qz2f5 Qz316 Qz319 Qz6b6 Qz5eb Qz437 Qz22 Qz1c7b Qz2b7 Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz101b Qz100d Qz101c Qz1c85 Qz117c Qz1c86.
Import extra.
Local Opaque guestAst.


Import alist.
Import Qz1247.
Import Qz1c77 Qz5e5 Qz2b7 Qz1c7b Qz162 Qz1c8c.

Import Qz16e5 Qz16ea Qz16e4 Qz16e9 Qz1242 Qz1680 Qzd6c Qz9fa Qz9f7 Qz9fd Qz843 Qz46 Qz1c8a Qz1c89 Qz16db Qz1c84 Qz5e4.
Example delete_calls_read:forall p,forallb(fun f=>checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p f)
(callees(function_body guestFn_htab_del))=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Theorem delete_writes_below_scratch {F}(s:state 64 F) args b ls rt addr r:
code s=guest_table ->Qz7e.entry_call s(strlit "htab_del")args b ls rt ->
del_ready(set_locals ls(dec_clock s))r ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter Ready High.
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C hd_lookup Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
pose proof Ready as(_ & T & h & _ & _ & _ & Contents).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as((Head & Nodes & Ord) & _).
pose proof(Qz1680.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & f & xs & body & loc & sh & Lex & Here & Entry & Path)].
- destruct q;try exact Logic.I.
+ intros dst v Dest Value.
match type of L with lreach _ _ (Store ?de ?dv)_=>destruct(hdr_de de)eqn:Hdr end.
* refine(htab_header_misses s u (strlit "htab_del") args _ ls rt (table_address r) addr _ _ dst v
ltac:(right;left;reflexivity) C Enter T _ _ L Hdr Dest Value).
-- right;change(w2n heap_limit)with scratchStart in Ord;lia.
-- pose proof(w2n_lt heap_limit);lia.
* destruct(del_sites en u r _ _ dst Ready L Hdr Dest)as(Ar & Range).
apply len1_misses;[exact(shkp_store(fun d=>negb(hdr_de d))_ _ _ _ _ u v del_shape Shapes L ltac:(cbv beta;rewrite Hdr;reflexivity)Value)|].
apply(arrays_miss (table_address r) _ _ _ addr dst Ar);[unfold arrays_apart;change(w2n heap_limit)with scratchStart in Ord;split;right;lia|exact Range].
+ assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(function_body guestFn_htab_del))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _ (lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof((proj1(forallb_forall _ _))(delete_calls_read p) f (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Here))as Read.
pose proof(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) (function_body guestFn_htab_del) en addr C
ltac:(intros;discriminate) 12 p st f xs body loc sh (lreach_reached _ _ _ _ Lex) Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End Qz1db4.

Module Qz1db5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz5e6 Qz5 Qz3 Qz7e Qz19d Qz1d Qz1a3 Qz46c Qz2f4 Qz46b Qz5e3 Qz43b Qz43c Qz4a Qz431 Qz4b Qz17 Qz31f Qz1a2 Qz1 Qz63 Qz2f5 Qz316 Qz319 Qz6b6 Qz5eb Qz437 Qz22 Qz1c7b Qz2b7 Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz101b Qz100d Qz101c Qz1c85 Qz117c Qz1c86.
Import extra.
Local Opaque guestAst.


Import alist.
Import Qz1247.
Import Qz1c77 Qz5e5 Qz2b7 Qz1c7b Qz162 Qz1c8c.

Import Qz16e5 Qz16ea Qz16e4 Qz16e9 Qz1242 Qz1680 Qzd6c Qz9fa Qz9f7 Qz9fd Qz843 Qz46 Qz1c8a Qz1c89 Qz16db Qz1c84 Qz5e4.
Import Qz1da4.
Definition alloc_writer f:=bool_decide(f=strlit "htab_new_leaf" \/ f=strlit "htab_new_internal").
Definition insertion_allocation_sites {F}(en:state 64 F)addr:=
forall p st f xs b loc sh,lreach(function_body guestFn_htab_set)en p st ->calls_here p f xs ->
alloc_writer f=true ->Qz7e.entry_call st f xs b loc sh ->
table_writes_separate b(set_locals loc(dec_clock st))addr.
Example insert_calls_read:forall p,forallb(fun f=>alloc_writer f || checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p f)
(callees(function_body guestFn_htab_set))=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Theorem insertion_writes_below_scratch {F}(s:state 64 F) args b ls rt addr hp r:
code s=guest_table ->Qz7e.entry_call s(strlit "htab_set")args b ls rt ->
set_ready(set_locals ls(dec_clock s))hp r ->scratchStart<=w2n addr ->
insertion_allocation_sites(set_locals ls(dec_clock s))addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter Ready High Alloc.
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C hs_lookup Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
pose proof Ready as(_ & T & _ & _ & _ & _ & _ & Contents).
destruct Contents as(_ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as((Head & Nodes & Ord) & _).
pose proof(Qz1680.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & f & xs & body & loc & sh & Lex & Here & Entry & Path)].
- destruct q;try exact Logic.I.
+ intros dst v Dest Value.
match type of L with lreach _ _ (Store ?de ?dv)_=>destruct(hdr_de de)eqn:Hdr end.
* refine(htab_header_misses s u (strlit "htab_set") args _ ls rt (table_address r) addr _ _ dst v
ltac:(left;reflexivity) C Enter T _ _ L Hdr Dest Value).
-- right;change(w2n heap_limit)with scratchStart in Ord;lia.
-- pose proof(w2n_lt heap_limit);lia.
* apply len1_misses;[exact(shkp_store(fun d=>negb(hdr_de d))_ _ _ _ _ u v set_shape Shapes L ltac:(cbv beta;rewrite Hdr;reflexivity)Value)|].
refine(set_sites en u hp r addr _ _ dst Ready Shapes (or_intror High) _ L Hdr Dest).
unfold arrays_apart;change(w2n heap_limit)with scratchStart in Ord;split;right;lia.
+ assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(function_body guestFn_htab_set))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _ (lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof((proj1(forallb_forall _ _))(insert_calls_read p) f (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Here))as Read.
apply Bool.orb_true_iff in Read;destruct Read as[Writer|Read].
{ pose proof(Alloc _ _ _ _ _ _ _ Lex Here Writer Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)]. }
pose proof(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) (function_body guestFn_htab_set) en addr C
ltac:(intros;discriminate) 12 p st f xs body loc sh (lreach_reached _ _ _ _ Lex) Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End Qz1db5.

Module Qz1db6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz17 Qz1d Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz101c Qz1247 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Definition header_stmt(q:prog 64):bool:=match q with
|Store de _=>hdr_de de|StoreByte _ _=>false|_=>true end.
Lemma header_body_separate {F}(s:state 64 F) f args b ls rt tab addr:
In f hfams ->code s=guest_table ->Qz7e.entry_call s f args b ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "t")tab ->w2n tab+88<=scratchStart ->
scratchStart<=w2n addr ->forallb header_stmt(subs b)=true ->
(forall p st g xs body loc sh,lreach b(set_locals ls(dec_clock s))p st ->calls_here p g xs ->
Qz7e.entry_call st g xs body loc sh ->table_writes_separate body(set_locals loc(dec_clock st))addr) ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros Family C Enter T Fit High Check Calls.
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & g & xs & body & loc & sh & Lex & Here & Entry & Path)].
- pose proof((proj1(forallb_forall _ _))Check _ (lreach_sub _ _ _ _ L))as Site.
destruct q;try exact Logic.I;[|discriminate Site].
intros dst v Dest Value;refine(htab_header_misses s u f args b ls rt tab addr _ _ dst v Family C Enter T
_ _ L Site Dest Value).
+ right;lia.
+ change scratchStart with (w2n heap_limit)in Fit;pose proof(w2n_lt heap_limit);lia.
- pose proof(Calls _ _ _ _ _ _ _ Lex Here Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
Local Abbreviation grow_body:=(function_body guestFn_htab_grow).
Example grow_writer_checks:forallb header_stmt(subs grow_body)=true /\
forall p,forallb(fun f=>bool_decide(f=strlit "memcpy") || checked_writer_sites(fun _=>false)(fun _ _=>true) 10 p f)
(callees grow_body)=true.
Proof. split;[reflexivity|intro p;vm_compute;reflexivity]. Qed.
Theorem initialized_growth_writes input ctxt s0 k s args b ls rt (tab keys nodes order:word 64) cap stride addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Qz7e.entry_call s(strlit "htab_grow")args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached Qz1d.entry_call start b en ->has_word en(strlit "t")tab ->
gas_cell en tab 80=panSem.Word(n2w cap) ->gas_cell en tab 8=panSem.Word(n2w stride) ->
array_ranges tab nodes order cap ->w2n keys+(cap+1)*stride<=w2n nodes ->
scratchStart<=w2n addr ->table_writes_separate b en addr.
Proof.
intros D start Enter en At T Cap Stride (Head & Nodes & Ord) Keys High.
assert(C:code s=guest_table)by exact(path_code _ start(evaluate_decls_functions _ guestAst s0 D)_ en At).
assert(Fn:FLOOKUP guest_table(strlit "htab_grow")=Some([(strlit "t",One)],(grow_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
change(w2n heap_limit)with scratchStart in Ord.
apply(header_body_separate s (strlit "htab_grow") args _ ls rt tab addr ltac:(cbn;tauto) C Enter T ltac:(lia) High(proj1 grow_writer_checks)).
intros p st g xs body loc sh Lex Here Entry.
pose proof((proj1(forallb_forall _ _))(proj2 grow_writer_checks p) g (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Here))as Mark.
apply Bool.orb_true_iff in Mark;destruct Mark as[Copy|Read].
- apply bool_decide_spec in Copy;subst g.
apply(reached_bulk_copy st xs body loc sh addr (lreach_code _ en _ st C Lex) Entry);[|exact High].
refine(table_grow_copy_bulk en st p xs tab cap stride C T Cap Stride _ _ Lex Here).
+ intros w [->|[->| ->]];lia.
+ intros nm shape a tail u Alloc.
destruct(initialized_allocation_room input ctxt s0 k nm shape a tail u D
(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Alloc)))as(hp & Ptr & _ & Bound & _).
exists hp;auto.
- exact(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) grow_body en addr C ltac:(intros;discriminate)
10 p st g xs body loc sh(lreach_reached _ _ _ _ Lex)Here Read Entry).
Qed.
End Qz1db6.

Module Qz1db7.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz17c Qz101c Qz3 Qz1 Qz17b Qz186 Qz1017 Qz17 Qz31f Qz7e Qz100e Qz100d Qz5 Qz1a3 Qz1d Qzdb Qz162 Qz2ff Qz4ac Qz60f Qz1c7e Qzee6.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation node_body:=(function_body guestFn_htab_new_node).
Local Abbreviation grow_body:=(function_body guestFn_htab_grow).

Lemma new_node_growth_state {F}(en caller:state 64 F) tab:
has_word en(strlit "t")tab ->lreach node_body en grow_call caller ->
has_word caller(strlit "t")tab /\memory caller=memory en.
Proof.
intros T At;rewrite new_node_shape in At.
pose proof(lreach_lkeep(strlit "t")node_body en grow_call caller eq_refl
ltac:(now rewrite new_node_shape))as Same.
split;[unfold has_word;now rewrite Same|].
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad & _)|(v & _ & Route)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Route)as[(Bad & _)|[Left|(m & Test & Next)]];[discriminate Bad| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ Left(conj eq_refl eq_refl:calls_here grow_call(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I). }
destruct(ifskip_none _ _ _ _ Test)as(w & _ & [(_ & Free)|(_ & ->)]);[exfalso;eapply free_arm_exits;exact Free|].
unfold after_free in Next;destruct(lreach_dec _ _ _ _ _ _ _ Next)as[(Bad & _)|(u & _ & Route2)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Route2)as[(Bad & _)|[Left|(z & _ & Rest)]];[discriminate Bad| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Rest(conj eq_refl eq_refl:calls_here grow_call(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I). }
destruct(lreach_if _ _ _ _ _ _ Left)as[(Bad & _)|(flag & _ & Branch)];[discriminate Bad|].
destruct(negb _)in Branch.
- apply lreach_plain2 in Branch;destruct Branch as(_ & ->);reflexivity.
- pose proof(allcalls_reach _ _ _ _ _ _ Branch(conj eq_refl eq_refl:calls_here grow_call(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I).
Qed.
End Qz1db7.

Module Qz1db8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz17 Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz101c Qz1247 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1db6 Qzee6 Qz1db7 Qz17b Qz16e5 Qz17c Qz186 Qz100e.
Local Abbreviation node_body:=(function_body guestFn_htab_new_node).
Definition is_call (p:prog 64):=match p with Call _ _ _|DecCall _ _ _ _ _=>true|_=>false end.
Lemma node_callee p f xs:In p(subs node_body) ->calls_here p f xs ->
p=grow_call /\f=strlit "htab_grow" /\xs=[Var Local(strlit "t")].
Proof.
intros Site Here;assert(H:is_call p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;reflexivity).
assert(I:In p(filter is_call(subs node_body)))by(apply filter_In;auto).
change(In p [grow_call])in I;destruct I as[<-|[]];cbn[calls_here]in Here;destruct Here as[<- <-];auto.
Qed.
Theorem initialized_node_writes input ctxt s0 k s args b ls rt tab keys nodes order pos size stride cap free next heap addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Qz7e.entry_call s(strlit "htab_new_node")args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached Qz1d.entry_call start b en ->node_ready en tab keys nodes order pos size stride cap free next heap ->
scratchStart<=w2n addr ->table_writes_separate b en addr.
Proof.
intros D start Enter en At Ready High.
pose proof Ready as(C & T & ((Head & NR & Ord) & _ & Keys & _) & Header & _).
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C nn_lookup Look)as ->.
change(w2n heap_limit)with scratchStart in Ord.
apply(header_body_separate s (strlit "htab_new_node") args _ ls rt tab addr ltac:(cbn;tauto) C Enter T ltac:(lia) High eq_refl).
intros p st g xs body loc sh Lex Here Entry.
destruct(node_callee p g xs(lreach_sub _ _ _ _ Lex)Here)as(-> & -> & ->).
destruct(new_node_growth_state en st tab T Lex)as(Tst & Same).
pose proof(lreach_code _ en _ st C Lex)as Cst.
pose proof(hfam_t_value st(strlit "htab_grow")(strlit "t")[] body loc sh ltac:(cbn;tauto) Cst Entry)as Arg.
assert(Inside:reached Qz1d.entry_call start body(set_locals loc(dec_clock st)))by
exact(call_lift _ _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Lex)) Here Entry _ _(reached_root _ _)).
apply(initialized_growth_writes input ctxt s0 k st _ body loc sh tab keys nodes order cap stride addr D Entry Inside).
- unfold has_word in *;now rewrite Arg.
- change(gas_cell st tab 80=panSem.Word(n2w cap));unfold gas_cell;rewrite Same;exact(proj2(Header 80 _ (or_intror(or_intror(or_introl eq_refl))))).
- change(gas_cell st tab 8=panSem.Word(n2w stride));unfold gas_cell;rewrite Same;exact(proj2(Header 8 _ (or_intror(or_intror(or_intror eq_refl))))).
- exact(conj Head(conj NR Ord)).
- exact Keys.
- exact High.
Qed.
End Qz1db8.

Module Qz1db9.
Import Qz1c81.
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
Import Qz15d Qz46 Qz4b Qz4c Qz4d Qz49 Qz8c Qz7f Qz3c Qz5 Qz3 Qz64 Qz1b Qze5 Qz17e Qz93 Qza4.
Import Qz15e Qza5 Qz17b Qz17f.
Import Qz180.
Import Qz181 Qz17d.
Import Qz157 Qz15c.
Import Qz183 Qz182.
Import Qz185.
Import Qz186 Qz519.
Import Qz7 Qz18.
Import Qz51a Qz518 Qz184 Qz15f Qz15b Qz162 Qz17c Qz159.
Import Parameters.
Import Qz31f Qz7e Qz100d Qz1c77 Qz1c7e Qz100e Qz101c Qz941 Qzfb8.
(* htab_new_leaf's key copy memcpy([t+32]+n*stride,key,klen): n is the index returned by htab_new_node, a free-list entry
   or next after growth (allocated_node_layout covers both), and the post-call leaf_array_layout gives
   keys+n*stride+klen<=nodes<=heap_limit=scratchStart. *)
Theorem new_leaf_copy_after_node {F}(s u:state 64 F) q f args tab size stride pos:
has_word s(strlit "t")tab ->
(forall b ls rt id z,Qz7e.entry_call s(strlit "htab_new_node")[Var Local(strlit "t")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return id),z) ->
exists actual ks ns ord capacity,id=ValWord actual /\ leaf_array_layout z tab actual size stride ks ns ord pos capacity) ->
lreach(function_body guestFn_htab_new_leaf)s q u ->calls_here q f args ->bulk_f f=true ->bulk_heap u f args.
Proof.
intros T Post R Here Bf.
destruct(bulk_cases f Bf)as[->| ->];[exfalso;pose proof(allcalls_reach _ _ _ _ _ _ R Here)as I;vm_compute in I;exact I|].
unfold function_body in R;cbn[guestFn_htab_new_leaf body]in R.
(* n := htab_new_node(t) *)
destruct(lreach_deccall _ _ _ _ _ _ _ _ R)as[(-> & _)|(b & ls & rt & id & z & En & Node & Sh & R1)];[notsite Here|].
destruct(Post b ls rt id z En Node)as(actual & ks & ns & ord & capacity & -> & Layout).
set(pre:=set_var(strlit "n")(ValWord actual)(set_locals(locals s)z))in R1.
assert(Tp:has_word pre(strlit "t")tab)by(apply bind_other;[discriminate|exact T]).
assert(Ip:has_word pre(strlit "n")actual)by exact(bind_same _ _ _).
destruct Layout as(Ranges & Ix & Bound & KLow & Room & Small & Len & Str & Key & Nodes & Count & Ord).
(* klen := [t+0]; stride := [t+8] *)
destruct(Qz1c81.tdecl _ _ _ _ _ _ _ _ _(Qz100d.lr0 _ pre)R1)as[(-> & _)|(v1 & E1 & _ & R2)];[notsite Here|].
change(eval pre(table_arg 0)=Some v1)in E1;rewrite(header_read_at _ _ _ _ Tp(proj1 Len)(proj2 Len))in E1;injection E1 as <-.
set(one:=set_var(strlit "klen")(ValWord(n2w size))pre)in R2.
assert(T1:has_word one(strlit "t")tab)by(apply bind_other;[discriminate|exact Tp]).
destruct(Qz1c81.tdecl _ _ _ _ _ _ _ _ _(Qz100d.lr0 _ one)R2)as[(-> & _)|(v2 & E2 & _ & R3)];[notsite Here|].
change(eval one(table_arg 8)=Some v2)in E2;rewrite(header_read_at _ _ _ _ T1(proj1 Str)(proj2 Str))in E2;injection E2 as <-.
set(two:=set_var(strlit "stride")(ValWord(n2w stride))one)in R3.
assert(T2:has_word two(strlit "t")tab)by(apply bind_other;[discriminate|exact T1]).
assert(I2:has_word two(strlit "n")(n2w(w2n actual)))by(rewrite n2w_w2n;repeat(apply bind_other;[discriminate|]);exact Ip).
assert(S2:has_word two(strlit "stride")(n2w stride))by exact(bind_same _ _ _).
assert(K2:has_word two(strlit "klen")(n2w size))by(apply bind_other;[discriminate|exact(bind_same _ _ _)]).
(* memcpy(keys+n*stride,key,klen) *)
destruct(lreach_seq _ _ _ _ _ R3)as[(-> & _)|[Rl|(w & _ & Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
apply lreach_plain2 in Rl;destruct Rl as(-> & ->).
cbn[calls_here]in Here;destruct Here as[_ <-].
split;[intro Q;discriminate Q|intros _ d src n Av].
destruct(mmap3 _ _ _ _ _ _ _ Av)as(A1 & _ & A3).
cbn[eval]in A3;rewrite K2 in A3;injection A3 as <-.
assert(D:eval two leaf_copy_dest=Some(ValWord(ks+n2w(w2n actual*stride))%w)).
{ unfold leaf_copy_dest;cbn[eval extra.OPT_MMAP];rewrite(header_read_at _ _ _ _ T2(proj1 Key)(proj2 Key)),I2,S2.
change(Some(ValWord(ks+((n2w(w2n actual)*n2w stride)+n2w 0))%w)=Some(ValWord(ks+n2w(w2n actual*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
change(eval two leaf_copy_dest=Some(ValWord d))in A1;rewrite D in A1;injection A1 as <-.
destruct Ranges as(NLow & NRoom & ORoom);change(w2n heap_limit)with 2952790016 in ORoom.
pose proof(w2n_lt ns)as Lns;change(dimword 64)with 18446744073709551616 in *.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change scratchStart with 2952790016;lia.
Qed.
End Qz1db9.

Module Qz1dba.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz17 Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz101c Qz1247 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1db6 Qzee6 Qz1db7 Qz17b Qz17c Qz186 Qz100e.

Import Qz1db8 Qz1db9 Qz1c8d Qz1c7e Qz1c77 Qz184 Qz15f Qz1686 Qz16e5.
Definition alloc_name leaf:=if leaf:bool then strlit "htab_new_leaf" else strlit "htab_new_internal".
Definition alloc_body leaf:=function_body(if leaf:bool then guestFn_htab_new_leaf else guestFn_htab_new_internal).
Definition alloc_stmt(q:prog 64):bool:=match q with
|Store de _=>hdr_de de || bc_de de|StoreByte _ _=>false|_=>true end.
Lemma alloc_checks leaf:forallb alloc_stmt(subs(alloc_body leaf))=true /\
forall (p:prog 64),forallb(fun f=>bool_decide(f=strlit "htab_new_node") || (leaf && bool_decide(f=strlit "memcpy")))
(callees(alloc_body leaf))=true.
Proof. destruct leaf;split;[reflexivity|intro;reflexivity|reflexivity|intro;reflexivity]. Qed.
Lemma alloc_node_origin {F} leaf(en st:state 64 F)p xs:
lreach(alloc_body leaf)en p st ->calls_here p(strlit "htab_new_node")xs ->
st=en /\xs=[Var Local(strlit "t")].
Proof.
intros Lex Here;destruct leaf;cbn[alloc_body function_body guestFn_htab_new_leaf guestFn_htab_new_internal body]in Lex;
apply lreach_deccall_inv in Lex;destruct Lex as[[-> ->]|(bd & ls & rt & val & z & _ & _ & _ & _ & Tail)];
try solve [cbn[calls_here]in Here;destruct Here as[_ <-];split;reflexivity];
pose proof(allcalls_reach _ _ _ _ _ _ Tail Here)as Bad;vm_compute in Bad;contradiction.
Qed.
Theorem initialized_allocation_writes input ctxt s0 k leaf s args b ls rt tab keys nodes order pos size stride cap free next heap addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Qz7e.entry_call s(alloc_name leaf)args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached Qz1d.entry_call start b en ->node_ready en tab keys nodes order pos size stride cap free next heap ->
scratchStart<=w2n addr ->table_writes_separate b en addr.
Proof.
intros D start Enter en At Ready High.
pose proof Ready as(C & T & ((Head & NR & Ord) & _) & _).
assert(Fam:In(alloc_name leaf)hfams)by(destruct leaf;cbn;tauto).
assert(B:b=alloc_body leaf).
{ destruct(halloc_lookup(alloc_name leaf)ltac:(destruct leaf;[left|right];reflexivity))as(ps & rf & Fn).
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as Eq;rewrite Eq.
destruct leaf;reflexivity. } subst b.
pose proof(alloc_store_layout_high en tab keys nodes order pos size stride cap free next heap addr Ready High)as Layout.
pose proof(Qz1680.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & st & f & xs & bd & loc & sh & Lex & Here & Entry & Path)].
- pose proof((proj1(forallb_forall _ _))(proj1(alloc_checks leaf)) _ (lreach_sub _ _ _ _ L))as Site.
destruct q;try exact Logic.I;[|discriminate Site].
intros dst v Dest Value;apply Bool.orb_true_iff in Site as[Hdr|BC].
+ refine(htab_header_misses s u _ args _ ls rt tab addr _ _ dst v Fam C Enter T _ _ L Hdr Dest Value).
* right;change(w2n heap_limit)with scratchStart in Ord;lia.
* pose proof(w2n_lt heap_limit);lia.
+ destruct leaf;[exact(leaf_store_layout en u addr _ _ dst v Layout Shapes L BC Dest Value)|
exact(int_store_layout en u addr _ _ dst v Layout Shapes L BC Dest Value)].
- pose proof((proj1(forallb_forall _ _))(proj2(alloc_checks leaf) p) f (calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex)Here))as Mark.
assert(S:table_writes_separate bd(set_locals loc(dec_clock st))addr).
{ apply Bool.orb_true_iff in Mark;destruct Mark as[Node|Copy].
- apply bool_decide_spec in Node;subst f;destruct(alloc_node_origin leaf en st p xs Lex Here)as(-> & ->).
destruct(node_ready_call en _ _ _ _ _ _ _ _ _ _ _ bd loc sh Ready Entry)as(_ & Child).
exact(initialized_node_writes input ctxt s0 k en _ bd loc sh tab keys nodes order pos size stride cap free next heap addr
D Entry (call_lift _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Lex))Here Entry _ _(reached_root _ _)) Child High).
- apply Bool.andb_true_iff in Copy as[Lf Copy];subst leaf;apply bool_decide_spec in Copy;subst f.
apply(reached_bulk_copy st xs bd loc sh addr(lreach_code _ en _ st C Lex) Entry);[|exact High].
refine(new_leaf_copy_after_node en st p _ xs tab size stride pos T _ Lex Here eq_refl).
intros node env rt' id z E Run.
destruct(node_ready_call en _ _ _ _ _ _ _ _ _ _ _ node env rt' Ready E)as(-> & Child).
destruct(node_post _ z _ _ _ _ _ _ _ _ _ _ _ _ Child Run)as(idx & ks & ns & ord & capacity & Ret & Lay & _).
exists idx,ks,ns,ord,capacity;auto. }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End Qz1dba.

Module Qz1dbb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz17 Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz101c Qz1247 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1db6 Qzee6 Qz1db7 Qz17b Qz17c Qz186 Qz100e.

Import Qz1db8 Qz1db9 Qz1c8d Qz1c7e Qz1c77 Qz184 Qz15f Qz1686.
Import Qz1db5 Qzd6c Qz46 Qz1dba Qz16e9 Qz1da4 Qz16e5.
Theorem initialized_high_insertion input ctxt s0 k s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
Qz7e.entry_call s(strlit "htab_set")args b ls rt ->let en:=set_locals ls(dec_clock s)in
reached Qz1d.entry_call start b en ->scratchStart<=w2n addr ->
(exists hp r,set_ready en hp r) ->table_writes_separate b en addr.
Proof.
intros D start Enter en At High (hp & r & Ready).
pose proof Ready as(M & T & _).
pose proof(proj1 M)as C.
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C hs_lookup Look)as ->.
pose proof(Qz1680.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply(insertion_writes_below_scratch s args _ ls rt addr hp r C Enter Ready High).
intros p st f xs body loc sh Lex Here Writer Entry.
destruct(set_node_ready en hp r Ready)as(pos & next & live & slots & Rd & _).
pose proof Rd as(_ & _ & ((Head & NR & Ord) & _) & _ & _ & Floor & _).
apply bool_decide_spec in Writer.
destruct(set_alloc_sites en st hp r(n2w 0)p f xs body loc sh Ready Shapes
ltac:(change(w2n(n2w 0:word 64))with 0;lia)
ltac:(unfold arrays_apart;change(w2n(n2w 0:word 64))with 0;split;left;lia) Lex Here Writer Entry)
as(tab & keys & nodes & order & position & size & stride & capacity & free & n & heap & Child & _).
assert(Origin:reached Qz1d.entry_call start body(set_locals loc(dec_clock st)))by
exact(call_lift _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(lreach_reached _ _ _ _ Lex))Here Entry _ _(reached_root _ _)).
destruct Writer as[->| ->];
[exact(initialized_allocation_writes input ctxt s0 k true st xs body loc sh tab keys nodes order position size stride capacity free n heap addr D Entry Origin Child High)|
exact(initialized_allocation_writes input ctxt s0 k false st xs body loc sh tab keys nodes order position size stride capacity free n heap addr D Entry Origin Child High)].
Qed.
End Qz1dbb.

Module Qz1dbc.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15f Qz2a0 Qz2f9 Qz162 Qz117c Qz319 Qz4b Qz1ad Qz1 Qz3 Qz5 Qz7e Qz31f Qz19d Qz44 Qz49 Qz3c Qz4d Qz1d Qz63.

Open Scope N_scope.
Local Opaque evaluate.

Import extra.
Import Qz1c7c Qz46 Qz6c7 Qz2b7 Qz2f0 Qz97e Qz22 Qz1a2 Qz12c7.
Local Opaque guestAst guest_table.


Import lemmas.
Import Qz1c87 Qz117d Qz1c88 Qz1c84 Qz5e4 Qz1a3 Qz100d Qz1247 Qz1686 Qz1684 Qz16db Qz16dc.

Import Qz1c89 Qz1c8a Qz1c8b Qz1c86 Qz6c5 Qz6c8 Qz6b7 Qz6b8 Qz6ba Qz2ff Qz2bf Qz437 Qz6c2 Qz6c4 Qz17.

Import Qz1c8c Qz1c8f Qz1c85.

Import Qz1c90 Qz16e4 Qz101c Qz16b1.

Import Qzdd6 Qz1418 Qzdd7 Qzdd9 Qzd83 Qzdd8 Qz16ea Qzd57.
Local Opaque evaluate guest_table guestAst.

Import Qz1c91 Qz93 Qz162a Qz191 Qz464 Qz196 Qzdde Qz162d.

Import Qz1daf Qz1db0.

Import Qz1db1 Qz1c8d Qz1250 Qz1247 Qz1c77.
Definition journal_name (del:bool):=if del then strlit "jdel" else strlit "jset".
Definition table_update f:=bool_decide(f=strlit "htab_set" \/ f=strlit "htab_del").
Definition table_update_sites {F} root(en:state 64 F)addr:=forall site s f args b ls rt,
reached root en site s ->calls_here site f args ->table_update f=true ->Qz7e.entry_call s f args b ls rt ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Definition journal_params(del:bool):list(varname*shape):=
[(strlit "t",One);(strlit "key",One)]++ (if del then [] else [(strlit "value",One)]).
Example jname_declaration:forall del,FLOOKUP guest_table(journal_name del)=Some(journal_params del,(journal_root del,One)).
Proof. destruct del;vm_compute;reflexivity. Qed.
Example journal_sources:forall del,bodyof(journal_name del)=journal_root del /\List.In(journal_name del)bulkF1.
Proof. destruct del;split;[vm_compute;reflexivity|repeat first[left;reflexivity|right]|vm_compute;reflexivity|repeat first[left;reflexivity|right]]. Qed.
Definition journal_read_call f:=member_name(map strlit["htab_get";"trap_with";"alloc"])f.
Example journal_read_checks:forall p,checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p(strlit "htab_get")=true /\
checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p(strlit "trap_with")=true /\
checked_writer_sites(fun _=>false)(fun _ _=>true) 12 p(strlit "alloc")=true.
Proof. intro p;vm_compute;repeat split;reflexivity. Qed.
Example journal_lexical_calls:forall del,forallb(fun f=>journal_read_call f || table_update f ||
bool_decide(f=strlit "memcpy"))(callees(journal_root del))=true.
Proof. destruct del;vm_compute;reflexivity. Qed.

Theorem journal_update_writes input ctxt s0 k del p s args b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start p s ->calls_here p(journal_name del)args ->
Qz7e.entry_call s(journal_name del)args b ls rt ->scratchStart<=w2n addr ->
table_update_sites (journal_root del)(set_locals ls(dec_clock s))addr ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Sites.
assert(C0:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C0 _ _ At)as C.
destruct args as[|a args].
{ exfalso;destruct Enter as(vs & Av & L & _);injection Av as <-.
unfold lookup_code in L;rewrite C,jname_declaration in L;destruct(_ && _)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_ & Shapes);apply bool_decide_spec in Shapes;destruct del;inversion Shapes. }
destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 0%nat (strlit "t")a C Enter (jname_declaration del)
eq_refl eq_refl)as(tab & -> & _ & T).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Origin.
set(en:=set_locals ls(dec_clock s))in *.
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(site & st & f & xs & body & loc & sh & Lex & Call & Entry & Path)].
- destruct q;try exact Logic.I.
+ intros dst v;exact(initialized_journal_store input ctxt s0 k del en u tab addr _ _ dst v D Origin T High L).
+ assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(journal_root del))=true)by(destruct del;reflexivity).
pose proof((proj1(forallb_forall _ _))No _ (lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof(lreach_reached _ _ _ _ Lex)as Site.
pose proof(calls_callees _ _ _ _ (lreach_sub _ _ _ _ Lex) Call)as In.
pose proof((proj1(forallb_forall _ _))(journal_lexical_calls del) f In)as Class.
assert(S:table_writes_separate body(set_locals loc(dec_clock st))addr).
{ apply orb_true_iff in Class as[Class|Eq].
- apply orb_true_iff in Class as[Read|Table];[|exact(Sites _ _ _ _ _ _ _ Site Call Table Entry)].
refine(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) (journal_root del) en addr C _ 12
site st f xs body loc sh Site Call _ Entry);[intros;discriminate|].
unfold journal_read_call,member_name in Read;apply existsb_exists in Read as(g & InG & Eq);apply bool_decide_spec in Eq;subst g.
destruct InG as[<-|[<-|[<-|[]]]];apply journal_read_checks.
- apply bool_decide_spec in Eq;subst f;destruct(journal_sources del)as(Bd & G).
exact(initialized_bulk_copy input ctxt s0 k (journal_name del) en site st xs body loc sh addr D G
ltac:(now rewrite Bd) ltac:(now rewrite Bd) Call Entry High). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.

Import Qz1db4 Qz1db5 Qz1dbb Qz16e9.
Definition journal_table_layouts {F} root(en:state 64 F):=forall site s f args b ls rt,
reached root en site s ->calls_here site f args ->table_update f=true ->Qz7e.entry_call s f args b ls rt ->
if bool_decide(f=strlit "htab_del") then exists r,del_ready(set_locals ls(dec_clock s))r
else exists hp r,set_ready(set_locals ls(dec_clock s))hp r.

Lemma journal_table_layouts_sound input ctxt s0 k root en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start root en ->scratchStart<=w2n addr ->journal_table_layouts root en ->table_update_sites root en addr.
Proof.
intros D start Origin High Tables site s f args b ls rt Visit Here Kind Enter.
pose proof(path_code _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin)as C.
specialize(Tables site s f args b ls rt Visit Here Kind Enter).
destruct(bool_decide(f=strlit "htab_del"))eqn:Del in Tables.
2:{ unfold table_update in Kind;apply bool_decide_spec in Kind;destruct Kind as[->|Eq].
- exact(initialized_high_insertion input ctxt s0 k s args b ls rt addr D Enter
(entry_reached _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Origin Visit)Here Enter) High Tables).
- subst f;discriminate Del. }
apply bool_decide_spec in Del;subst f;destruct Tables as(r & Ready).
exact(delete_writes_below_scratch s args b ls rt addr r (path_code _ _ C _ _ Visit) Enter Ready High).
Qed.

Theorem initialized_journal_sites input ctxt s0 k root en addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start root en ->scratchStart<=w2n addr ->journal_table_layouts root en ->
forall site s f args b ls rt,reached root en site s ->calls_here site f args ->nonce_journal_call f=true ->
Qz7e.entry_call s f args b ls rt ->table_writes_separate b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Origin High Layouts;pose proof(journal_table_layouts_sound input ctxt s0 k root en addr D Origin High Layouts)as Tables.
intros site s f args b ls rt Site Here Class Enter.
pose proof(reached_trans _ _ _ _ _ _ Origin Site)as At.
assert(J:forall del,f=journal_name del ->table_writes_separate b(set_locals ls(dec_clock s))addr).
{ intros del ->;apply(journal_update_writes input ctxt s0 k del site s args b ls rt addr D At Here Enter High).
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof Enter as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _
(path_code _ _ C _ _ At)(jname_declaration del)Look)as ->.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Site Here Enter)as Inside.
intros p u g xs body loc sh Visit Call Kind Entry;exact(Tables _ _ _ _ _ _ _
(reached_trans _ _ _ _ _ _ Inside Visit) Call Kind Entry). }
unfold nonce_journal_call,member_name in Class;apply existsb_exists in Class as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
destruct In as[<-|[<-|[<-|[]]]];[exact(Tables _ _ _ _ _ _ _ Site Here eq_refl Enter)|exact(J false eq_refl)|exact(J true eq_refl)].
Qed.
End Qz1dbc.

Module Qz1dbd.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1db3 Qz1db2 Qz1dbc Qz1db1 Qz1db0 Qzd57 Qzdd9 Qz1d Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22 Qz7e Qz19d Qzd6c Qzdea Qzd78 Qz9fd Qz67b Qz162 Qz16e9 Qz16ea Qz1da4 Qz4b Qz1 Qz1250 Qzdf8.
Open Scope N_scope.
Local Opaque evaluate.

Definition journal_target_layout {F}(en:state 64 F):=exists hp log r,
heap_ptr_at en hp /\FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
has_word en(strlit "t")(table_address r) /\reusable_instance_ready en hp r /\
forall base size,instance_segments r base size ->segment_apart log journal_bytes base size.

Theorem journal_target_updates input ctxt s0 k del en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(journal_root del)en ->journal_target_layout en ->
journal_table_layouts(journal_root del)en.
Proof.
intros D start Origin(hp & log & r & Hp & J & T & Row & Apart) site s f args b ls rt Visit Here Kind Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Origin)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(reached_journal_entry_layout start en (journal_root del) M(declaration_base _ _ _ D)
ltac:(destruct del;[right|left];reflexivity) Origin)as(h & log' & H' & Hi & Log & J' & Cap).
unfold heap_ptr_at in H',Hp;rewrite Hp in H';injection H' as <-;rewrite J in J';injection J' as <-.
unfold table_update in Kind;apply bool_decide_spec in Kind.
destruct(journal_mutation_frame en s del hp log (table_address r) site f args (proj1 Me) Hp Hi J Cap
ltac:(pose proof(w2n_lt heap_limit);lia) T Visit Here Kind)as(-> & -> & Named & next & Ptr & Bound & Frame).
set(entry:=set_locals ls(dec_clock s)).
assert(HereRow:reusable_instance_ready entry next r).
{ destruct Row as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(reusable_contents_frame en entry hp next (table_address r)(table_bytes r)(table_stride r)(table_lanes r)
(table_arrays_at r) Contents (proj1 Bound) Width eq_refl (eq_trans(proj2 Ms)(eq_sym(proj2 Me)))
(reached_byte_order _ _ _ _ Visit) _).
intros base size a Seg Cell;destruct(Apart base size Seg)as[Low|High];
pose proof(reusable_table_contents_segments en hp _ _ _ _ Contents Base Wide base size Seg)as(_ & _ & End);
change(memory s a=memory en a);apply Frame;unfold contained_word in Cell;[left;lia|lia|left;lia|lia]. }
assert(Name:has_word entry(strlit "t")(table_address r)).
{ destruct del;cbn[mutation_name mutation_args]in Enter;
[destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 0%nat _ _ (proj1 Ms) Enter hd_lookup eq_refl eq_refl)as(w & _ & V & N)|
destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 0%nat _ _ (proj1 Ms) Enter hs_lookup eq_refl eq_refl)as(w & _ & V & N)];
change(FLOOKUP(locals s)(strlit "t")=Some(ValWord w))in V;rewrite Named in V;injection V as <-;exact N. }
destruct del.
- change(exists r,del_ready entry r);exists r;split;[exact(proj1 Ms)|split;[exact Name|exists next;exact HereRow]].
- change(exists hp r,set_ready entry hp r);exists next,r;split;[exact Ms|split;[exact Name|split;[exact Ptr|exact(conj(proj2 Bound)HereRow)]]].
Qed.
End Qz1dbd.

Module Qz1dbe.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dbd Qz1dbc Qz1db2 Qz1da8 Qz1daa Qz6c4 Qz1db1 Qz12c7 Qzfcc SiteEm Qz100d Qz1247 Qz7e Qz31f Qz19d Qz1d Qz17 Qz3 Qz5 Qz2ff Qz16e9 Qz101c.
Open Scope N_scope.
Local Opaque evaluate.

Definition forwarded_update (p:prog 64):=match p with
| panLang.Call _ f xs | DecCall _ _ f xs _ =>
bool_decide(f=strlit "htab_del") || match xs with
| Var Local t::_=>bool_decide(f=strlit "htab_set") &&bool_decide(t=strlit "t")
| _=>false end
| _=>false end.

Example delegation_update_scope:
forallb(fun f=>memb f sender_callees)(callees deleg_body)=true /\
forallb(fun g=>forallb(fun f=>memb f sender_callees)(callees(bodyof g)))sender_callees=true /\
forallb(fun p=>negb(forwarded_update p))(subs deleg_body)=true /\
forallb(fun g=>bool_decide(g=journal_name false \/ g=journal_name true) ||
forallb(fun p=>negb(forwarded_update p))(subs(bodyof g))) sender_callees=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem forwarded_journal_origin {F}(en s:state 64 F) site:
code en=guest_table ->reached deleg_body en site s ->forwarded_update site=true ->
exists del u,reached deleg_body en (journal_root del)u /\ lreach(journal_root del)u site s.
Proof.
intros C Visit Mark;destruct delegation_update_scope as(A & B & No & Class).
pose (root_member:=fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I)).
pose (child_member:=fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)
(proj1(forallb_forall _ _)B g Ig) f I)).
destruct(activation_split _ _ _ _ Visit)as[L|(p & u & g & xs & b & ls & sh & Prior & Here & Enter & L)].
- pose proof(proj1(forallb_forall _ _)No _ (lreach_sub _ _ _ _ L))as Bad;change(negb(forwarded_update site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g sender_callees).
{ destruct(reached_closure deleg_body en sender_callees C root_member child_member _ _ Prior)as[P|(f & If & Ip)].
- exact(root_member g(calls_callees _ _ _ _ (lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(calls_callees _ _ _ _ Ip Here)). }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _ (path_code _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+ apply bool_decide_spec in K;destruct K as[->| ->];[exists false|exists true];
exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+ subst b;pose proof(proj1(forallb_forall _ _)K _ (lreach_sub _ _ _ _ L))as Bad;change(negb(forwarded_update site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End Qz1dbe.

Module Qz1dbf.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dbe Qz1dbd Qz1dbc Qz1da8 Qz1daa Qz6c4 Qz1db1 Qz1a3 Qz7e Qz31f Qz19d Qz1d Qz16ea Qz1db4 Qz16e9 Qz101c Qz1247 Qz100d Qz17 Qz5 Qz3 Qz1c8c.
Open Scope N_scope.
Local Opaque evaluate.

Definition authorization_table_inputs {F}(en:state 64 F):=
(forall del u,reached deleg_body en (journal_root del)u ->journal_target_layout u) /\
forall site s args b ls rt,reached deleg_body en site s ->calls_here site(strlit "htab_set")args ->
forwarded_update site=false ->sender_setter site=false ->recipient_setter site=false ->
Qz7e.entry_call s(strlit "htab_set")args b ls rt ->exists hp r,set_ready(set_locals ls(dec_clock s))hp r.

Theorem authorization_table_inputs_sound input ctxt s0 k en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deleg_body en ->authorization_table_inputs en ->journal_table_layouts deleg_body en.
Proof.
intros D start Root (Journal & Other) site s f args b ls rt Visit Here Kind Enter.
pose proof(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Root)as C.
destruct(forwarded_update site)eqn:Forward.
- destruct(forwarded_journal_origin en s site C Visit Forward)as(del & u & At & L).
exact(journal_target_updates input ctxt s0 k del u D(reached_trans _ _ _ _ _ _ Root At)(Journal del u At)
site s f args b ls rt (lreach_reached _ _ _ _ L) Here Kind Enter).
- unfold table_update in Kind;apply bool_decide_spec in Kind;destruct Kind as[->| ->].
+ destruct(sender_setter site)eqn:Sender.
* exact(sender_setter_ready input ctxt s0 k en site s args b ls rt D Root Visit Sender Here Enter).
* destruct(recipient_setter site)eqn:Recipient;[|exact(Other _ _ _ _ _ _ Visit Here Forward Sender Recipient Enter)].
exact(recipient_setter_ready input ctxt s0 k en site s args b ls rt D Root Visit Recipient Here Enter).
+ destruct site;try contradiction;destruct Here as[-> _];discriminate Forward.
Qed.
End Qz1dbf.

Module Qz1dc0.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dbf Qz1dbe Qz1da8 Qz1daa Qzfcc SiteEm Qz1247 Qz100d Qz6c4 Qz7e Qz31f Qz19d Qz17 Qz5 Qz3 Qz7f.
Open Scope N_scope.
Local Opaque evaluate.

Definition remaining_set_args (p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>
if bool_decide(f=strlit "htab_set") &&negb(forwarded_update p ||sender_setter p ||recipient_setter p)
then [xs] else []
|_=>[]end.
Definition delegation_nodes:=subs deleg_body++List.flat_map(fun g=>subs(bodyof g))sender_callees.
Definition delegated_set_arguments:=Eval vm_compute in List.flat_map remaining_set_args delegation_nodes.

Definition delegation_table_operand (x:exp 64):=
x=Var Local(strlit "written") \/x=Var Local(strlit "set_for") \/
x=gas_load(strlit "bs")72 \/x=gas_load(strlit "ts")8 \/x=gas_load(strlit "ts")24 \/
x=gas_load(strlit "ts")40 \/x=gas_load(strlit "ev")168.
Example delegated_set_arguments_checked:
List.Forall(fun xs=>exists x key value,xs=[x;key;value] /\delegation_table_operand x)delegated_set_arguments.
Proof.
repeat (apply List.Forall_cons;[eexists; eexists; eexists;split;[reflexivity|unfold delegation_table_operand;
repeat first[left;reflexivity|right];reflexivity]|]);apply List.Forall_nil.
Qed.

Lemma in_concatenated_sites {A B}(f:A->list B)l x y:
List.In x l ->List.In y(f x) ->List.In y(List.flat_map f l).
Proof. intros I J;apply List.in_flat_map;exists x;exact(conj I J). Qed.

Theorem remaining_setter_argument {F}(en s:state 64 F)site xs:
code en=guest_table ->reached deleg_body en site s ->calls_here site(strlit "htab_set")xs ->
forwarded_update site=false ->sender_setter site=false ->recipient_setter site=false ->
exists x key value,xs=[x;key;value] /\delegation_table_operand x.
Proof.
intros C Visit H Fw S R;destruct delegation_update_scope as(A & B & _).
assert(Node:List.In site delegation_nodes).
{ destruct(reached_closure deleg_body en sender_callees C
(fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I))
(fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)B g Ig) f I))
_ _ Visit)as[L|(g & Ig & Ip)];apply List.in_or_app.
- left;exact(lreach_sub _ _ _ _ L).
- right;exact(in_concatenated_sites (fun n=>subs(bodyof n))sender_callees g site Ig Ip). }
apply(proj1(List.Forall_forall _ _)delegated_set_arguments_checked).
change(List.In xs(List.flat_map remaining_set_args delegation_nodes));apply(in_concatenated_sites remaining_set_args delegation_nodes site xs Node).
unfold remaining_set_args;rewrite Fw,S,R;destruct site;try contradiction;destruct H as[-> ->];left;reflexivity.
Qed.
End Qz1dc0.

Module Qz1dc1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dbe Qz1da8 Qz1dbc Qz1628 Qz1db1 Qz1629 Qzfcc SiteEm Qz100d Qz1247 Qz6c4 Qz7e Qz31f Qz19d Qz1d Qz12c7 Qz17 Qz3 Qz5 Qz2ff Qz16e9 Qz101c Qz320 Qz2f4 Qz1a2 Qz1250 Qz1 Qz183 Qz1a3.
Open Scope N_scope.
Local Opaque evaluate.


Import lemmas.
Definition delegation_jset_args (args:list(exp 64)):=match args with
| panLang.Load One(Op asm.Add[Var Global g;Const off])::_ => bool_decide(g=strlit "ts") && ((w2n off=?16) || (w2n off=?48))
| _=>false end.
Lemma delegation_field_arg x xs:delegation_jset_args(x::xs)=true ->
x=journal_table_field 16 \/x=journal_table_field 48.
Proof.
cbn[delegation_jset_args];intros K.
repeat lazymatch type of K with (match ?q with _=>_ end = true)=>destruct q;try discriminate end.
apply andb_true_iff in K as[G O];apply bool_decide_spec in G;subst.
apply orb_true_iff in O as[O|O];apply N.eqb_eq in O;[left|right];
match type of O with w2n ?off=_=>rewrite <-(n2w_w2n off),O end;reflexivity.
Qed.
Definition delegation_jset_site (p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>negb(bool_decide(f=strlit "jset")) ||delegation_jset_args xs
|_=>true end.
Example delegation_jset_check:
forallb delegation_jset_site(subs deleg_body)=true /\
forallb(fun g=>forallb delegation_jset_site(subs(bodyof g)))sender_callees=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem delegation_jset_slot {F}(en u:state 64 F)tx:
code en=guest_table ->reached deleg_body en (journal_root false)u ->
FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
exists tab,has_word u(strlit "t")tab /\(leaf_table_slot u tx 16 tab \/leaf_table_slot u tx 48 tab).
Proof.
intros C Visit Ts;destruct journal_origin_checks as(Names & Parents & _).
destruct(reached_incoming journal_function_start(fun _=>false)Qz1628.journal_name Names Parents
deleg_body en u (journal_root false) C eq_refl eq_refl Visit eq_refl)
as(p & s & Prior & _ & [Bad|(f & xs & ls & rt & N & Here & Enter & ->)]);[discriminate Bad|].
pose proof(path_code _ _ C _ _ Prior)as Cs.
assert(Name:f=strlit "jset").
{ unfold Qz1628.journal_name in N;apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;[reflexivity|].
pose proof Enter as(vs & _ & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cs (jname_declaration true)Look)as Bad;discriminate Bad. }
subst f;destruct delegation_update_scope as(A & B & _);destruct delegation_jset_check as(R & All).
assert(Ok:delegation_jset_site p=true).
{ destruct(reached_closure deleg_body en sender_callees C
(fun f I=>memb_in f sender_callees(proj1(forallb_forall _ _)A f I))
(fun g f Ig I=>memb_in f sender_callees(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)B g Ig) f I))
_ _ Prior)as[L|(g & Ig & Ip)].
- exact(proj1(forallb_forall _ _)R _ (lreach_sub _ _ _ _ L)).
- exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)All _ Ig) _ Ip). }
assert(K:delegation_jset_args xs=true).
{ destruct p;try contradiction;destruct Here as[-> ->];exact Ok. }
destruct xs as[|x xs];[discriminate K|];apply delegation_field_arg in K.
destruct(checked_scalar_call_argument s _ _ _ ls rt _ _ _ 0%nat (strlit "t")x Cs Enter
(jname_declaration false)eq_refl eq_refl)as(tab & _ & V & T).
exists tab;split;[exact T|];destruct K as[->| ->];[left|right];apply(loaded_journal_slot s);assumption.
Qed.
End Qz1dc1.

Module Qz1dc2.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1dc1 Qz1dbd Qz1db1 Qz7e Qz19d Qz1d Qz6c4 Qzf0b Qz1627 Qzd6b Qzd6c Qz889 Qz4b Qz162 Qz31f Qz6b0 Qz1 Qzdd9 Qzd57 Qz183 Qz16e9 Qz101c Qz17 Qz3 Qz5 Qz9fd Qz67b.
Open Scope N_scope.
Local Opaque evaluate.

Theorem catalog_slot_row {F}(en:state 64 F)bs tx msg fence first owns tab:
runtime_tables_owning en bs tx msg fence first owns ->
runtime_catalog_slot en bs tx msg tab ->exists hp r,
heap_ptr_at en hp /\w2n hp<=w2n heap_limit /\table_address r=tab /\reusable_instance_ready en hp r /\apart_from owns r.
Proof.
intros(hp & old & fresh & warm & Ptr & _ & Fit & _ & _ & _ & _ & _ & _ & _ & B & T & W & Group & _)
(base & specs & spec & Which & Member & Slot).
assert(Row:exists r,List.In r ((old++fresh)++warm) /\table_address r=tab).
{ destruct Which as[(-> & ->)|[(-> & ->)|(-> & ->)]].
- destruct(catalog_member_address en bs _ _ spec tab B Member Slot)as(r & I & E).
exists r;split;[apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(catalog_member_address en tx _ _ spec tab T Member Slot)as(r & I & E).
exists r;split;[apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(catalog_member_address en msg _ _ spec tab W Member Slot)as(r & I & E).
exists r;split;[apply List.in_or_app;auto|exact E]. }
destruct Row as(r & I & Address);destruct(proj1 Group r I)as(Ready & Apart).
exists hp,r;auto.
Qed.

Theorem journal_slot_layout {F}(en:state 64 F)bs tx msg fence first owns log tab:
runtime_tables_owning en bs tx msg fence first owns ->owns log journal_bytes ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->has_word en(strlit "t")tab ->
runtime_catalog_slot en bs tx msg tab ->journal_target_layout en.
Proof.
intros Tables Log G T Slot;destruct(catalog_slot_row en bs tx msg fence first owns tab Tables Slot)
as(hp & r & Ptr & Fit & <- & Ready & Apart).
exists hp,log,r;exact(conj Ptr(conj G(conj T(conj Ready(fun b n S=>Apart _ _ _ _ Log S))))).
Qed.

Theorem delegated_jset_layout {F}(en u:state 64 F)bs tx msg fence first owns log:
code en=guest_table ->reached deleg_body en (journal_root false)u ->
runtime_tables_owning u bs tx msg fence first owns ->owns log journal_bytes ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->journal_target_layout u.
Proof.
intros C Visit Tables O G.
pose proof Tables as(h & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(delegation_jset_slot en u tx C Visit Ts)as(tab & Named & Slots).
apply(journal_slot_layout u bs tx msg fence first owns log tab Tables O G Named).
destruct Slots as[Slot|Slot];[exists tx,tx_rows,(Build_record_table 16 20 24 32)|exists tx,tx_rows,(Build_record_table 48 32 32 8)];
split;[right;left;auto|split;[cbn;tauto|exact Slot]|right;left;auto|split;[cbn;tauto|exact Slot]].
Qed.
End Qz1dc2.

Module Qz1dc3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1dc0 Qz1dc2 Qz1da5 Qz1da8 Qz1daa Qz1dbe Qz6c4 Qz16e9 Qz101c Qz17 Qz3 Qz5 Qz7e Qz31f Qz19d Qzf0b Qz1627 Qzd6b Qzd6c Qz889 Qz6b0 Qz1 Qz183 Qz1da4 Qz7f Qzdb Qz973 Qz6b5 Qz1250 Qz2ff Qz1853 Qz1d.
Open Scope N_scope.
Local Opaque evaluate.

Definition setter_row_input {F}(s e:state 64 F)(x:exp 64):=match x with
|Var Local name=>exists tab lo,sourceBase<=w2n tab /\has_word s name tab /\table_state s lo tab 20 24
|_=>exists bs tx msg fence first owns,runtime_tables_owning e bs tx msg fence first owns /\
(x=gas_load(strlit "ev")168 ->forall tab,eval s x=Some(ValWord tab) ->leaf_table_slot e msg 152 tab)
end.

Lemma loaded_global_slot {F}(s:state 64 F)g p off tab:
FLOOKUP(globals s)g=Some(ValWord p) ->eval s(gas_load g off)=Some(ValWord tab) ->leaf_table_slot s p off tab.
Proof.
intros G Read;destruct(table_field_loaded s g off _ Read)as(holder & w & Gl & Dom & Slot & E).
rewrite G in Gl;injection Gl as <-;injection E as <-;exact(conj Dom Slot).
Qed.

Theorem remaining_setter_rows {F}(en s:state 64 F)site xs b ls rt:
mapped en ->reached deleg_body en site s ->calls_here site(strlit "htab_set")xs ->
forwarded_update site=false ->sender_setter site=false ->recipient_setter site=false ->
Qz7e.entry_call s(strlit "htab_set")xs b ls rt ->
(forall x key value,xs=[x;key;value] ->setter_row_input s(set_locals ls(dec_clock s))x) ->
exists hp r,set_ready(set_locals ls(dec_clock s))hp r.
Proof.
intros M Visit Here Fw S R Enter Input;pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(remaining_setter_argument en s site xs(proj1 M)Visit Here Fw S R)as(x & key & value & -> & Cases).
specialize(Input x key value eq_refl).
destruct Cases as[->|[->|Fields]].
- destruct Input as(tab & lo & Base & T & St);exact(authorization_table_setter s _ key value tab lo b ls rt Ms Base T St Enter).
- destruct Input as(tab & lo & Base & T & St);exact(authorization_table_setter s _ key value tab lo b ls rt Ms Base T St Enter).
- destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 0%nat(strlit "t")x(proj1 Ms)Enter hs_lookup eq_refl eq_refl)
as(tab & _ & V & T).
set(e:=set_locals ls(dec_clock s))in *.
assert(Facts:exists bs tx msg fence first owns,runtime_tables_owning e bs tx msg fence first owns /\runtime_catalog_slot e bs tx msg tab).
{ destruct Fields as[->|[->|[->|[->| ->]]]];destruct Input as(bs & tx & msg & fence & first & owns & Tables & Warm);
exists bs,tx,msg,fence,first,owns;split;try exact Tables;
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
- exists bs,(block_rows++[account_index_table]),account_index_table;split;[auto|split;[apply List.in_or_app;right;now left|exact(loaded_global_slot s _ bs 72 tab Bs V)]].
- exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(loaded_global_slot s _ tx 8 tab Ts V)]].
- exists tx,tx_rows,(Build_record_table 24 52 56 32);split;[right;left;auto|split;[cbn;tauto|exact(loaded_global_slot s _ tx 24 tab Ts V)]].
- exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(loaded_global_slot s _ tx 40 tab Ts V)]].
- exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(Warm eq_refl tab V)]]. }
destruct Facts as(bs & tx & msg & fence & first & owns & Tables & Slot).
destruct(catalog_slot_row e bs tx msg fence first owns tab Tables Slot)as(hp & r & Ptr & Fit & <- & Ready & Apart).
exists hp,r;exact(conj Ms(conj T(conj Ptr(conj Fit Ready)))).
Qed.
End Qz1dc3.

Module Qz1dc4.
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

Import Qz1233 Qz195d Qzfcc SiteEm Qz1247.
Section Prefix.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variables(leaf callee_mark:prog 64->bool)(callee:funname->bool).
Hypothesis same:forall x y,memory_globals y=memory_globals x ->P x ->P y.
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.Qz1233.preserves_lexical_phrase root start P p.
Hypothesis calls:forall p f xs,callee f=true ->calls_here p f xs ->preserves_lexical_invocation root start P p f xs.
Hypothesis scope:forallb(fun p=>negb(leaf p) || forallb(fun q=>negb(callee_mark q))(subs p))(subs root)=true.
Theorem marked_lexical_invariant q t:
invariant_check leaf callee root=true ->P start ->lreach root start q t ->callee_mark q=true ->P t.
Proof.
intros Check Init At Mark.
assert(Both:forall p s,lreach root start p s ->lreach p s q t ->invariant_check leaf callee p=true /\ P s).
{ intros p s Path;induction Path as[|p s x v Path IH Edge];intros Tail;[auto|].
pose proof(join_lexical_paths _ _ _ _ _ _ (lrs _ _ _ _ _ _ (lr0 _ _) Edge)Tail)as From.
destruct(IH From)as(Q & Own).
assert(Off:leaf p=false).
{ pose proof(proj1(forallb_forall _ _)scope _ (lreach_sub _ _ _ _ Path))as G.
apply orb_true_iff in G as[G|G];[exact(proj1(negb_true_iff _)G)|].
pose proof(proj1(forallb_forall _ _)G _ (lreach_sub _ _ _ _ From))as Bad.
change(negb(callee_mark q)=true)in Bad;rewrite Mark in Bad;discriminate. }
clear IH From Tail;rename x into next.
destruct Edge;cbn[invariant_check]in Q;rewrite Off in Q;repeat rewrite andb_true_iff in Q.
- exact(conj Q(same s (set_var x val s) eq_refl Own)).
- exact(conj(proj1 Q)Own).
- destruct Q as[A B];exact(conj B(lexical_phrase_check root start P same leaf callee leaves calls p A s None u
(lrs _ _ _ _ _ _ Path(l_seql p q0 s))Own H Logic.I)).
- destruct Q as[A B];destruct(negb _);now split.
- exact(conj(proj2 Q)(same s (dec_clock s) eq_refl Own)).
- destruct Q as[Ord B];split;[cbn[invariant_check];rewrite Off,Ord,B;reflexivity|].
destruct H3 as[Normal|Next];rewrite ?Normal,?Next in H2.
+ exact(lexical_phrase_check root start P same leaf callee leaves calls p B (dec_clock s) None u
(lrs _ _ _ _ _ _ Path(l_wbody g p s w H H0 H1))(same s (dec_clock s) eq_refl Own)H2 Logic.I).
+ pose proof(byte_flow_sound p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- destruct Q as[Ready Later];split;[exact Later|].
apply(same u (set_var key val(set_locals(locals s)u)) eq_refl).
exact(calls(DecCall key sh f args _)f args Ready(conj eq_refl eq_refl)
s body ls rt (Some(panSem.Return val))u Path Own H H0 Logic.I). }
exact(proj2(Both q t At(lr0 _ _))).
Qed.
End Prefix.
End Qz1dc4.

Module Qz1dc5.
Import Base.
Import panLang.
Import panSem panProps.
Import Qz1233 Qz466 Qz7e Qz19d Qz51 Qz17 Qz1a3 Qz797 Qz5 Qz100d Qz109f Qz31f Qz2ff.
Import Qz1dc4 Qzfcc SiteEm Qz1247 Qz45f.
Section Heap.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis locality:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Variables (leaf mark:prog 64->bool)(callee:funname->bool).
Theorem observed_marked_heap q t:
mapped start ->invariant_check leaf callee root=true ->
forallb(fun p=>negb(leaf p) || forallb(fun q=>negb(mark q))(subs p))(subs root)=true ->
(forall p,leaf p=true ->ProofBatch0063.Qz1233.preserves_lexical_phrase root start P p) ->
(forall p f args,callee f=true ->calls_here p f args ->preserves_lexical_invocation root start P p f args) ->
P start ->lreach root start q t ->mark q=true ->P t.
Proof.
intros M Check Scope Leaves Calls Init At Mark.
set(Q:=fun s:state 64 F=>forall u,memory_globals u=memory_globals s ->memaddrs u=memaddrs start ->be u=be start ->P u).
assert(Same:forall s t,memory_globals t=memory_globals s ->Q s ->Q t).
{ intros s v E Hold u Eu;rewrite E in Eu;exact(Hold u Eu). }
assert(Domain:forall p z,lreach root start p z ->memaddrs z=memaddrs start /\be z=be start).
{ intros p z R;pose proof(lreach_reached _ _ _ _ R)as Path;split;[rewrite(proj2(path_mapped _ _ _ _ M Path));exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ Path)]. }
assert(Work:forall p f args,callee f=true ->calls_here p f args ->preserves_lexical_invocation root start Q p f args).
{ intros p f args A H s body ls rt r z Site Inv Enter E Flow u Obs Dom Byte.
destruct(Domain _ _ Site)as(D & B).
pose proof(Calls p f args A H s body ls rt r z Site (Inv s eq_refl D B) Enter E Flow)as End.
destruct(evaluate_invariants _ _ _ _ E)as(Dz & _ & Bz & _).
apply(locality z u Obs);[rewrite Dz;exact(eq_trans Dom(eq_sym D))|rewrite Bz;exact(eq_trans Byte(eq_sym B))|exact End]. }
assert(Leaf:forall p,leaf p=true ->ProofBatch0063.Qz1233.preserves_lexical_phrase root start Q p).
{ intros p On s o z Path Live Run Flow u Obs Dom Byte.
destruct(Domain _ _ Path)as(D & B).
pose proof(Leaves p On s o z Path (Live s eq_refl D B) Run Flow)as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Dz & _ & Bz & _).
apply(locality z u Obs);[rewrite Dz;exact(eq_trans Dom(eq_sym D))|rewrite Bz;exact(eq_trans Byte(eq_sym B))|exact End]. }
pose proof(marked_lexical_invariant root start Q leaf mark callee Same Leaf Work Scope q t Check
(fun u MG D B=>locality start u MG D B Init) At Mark)as Finish.
exact(Finish t eq_refl (proj1(Domain _ _ At))(proj2(Domain _ _ At))).
Qed.
End Heap.
End Qz1dc5.

Module Qz1dc6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Definition pair_setter(p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>match xs with Var Local n::_=>
bool_decide(f=strlit "htab_set") &&(bool_decide(n=strlit "written")||bool_decide(n=strlit "set_for"))
|_=>false end|_=>false end.
Example pair_local_scope:
forallb(excluded_entry pair_setter sender_member)(functions guestAst)=true /\
(keeps_local(strlit "written")after_set_for && nobind(strlit "written")after_set_for=true) /\
(keeps_local(strlit "set_for")after_set_for && nobind(strlit "set_for")after_set_for=true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma pair_member_input {F}(s e:state 64 F)written second name tab:
authorization_tables s written second ->(tab=written \/tab=second) ->has_word s name tab ->
setter_row_input s e (Var Local name).
Proof.
intros(hp & a & b & Ptr & Al & Max & Gr) InTab Named.
assert(I:exists ar,List.In(auth_row tab ar)[auth_row written a;auth_row second b]).
{ destruct InTab as[->| ->];[exists a;now left|exists b;right;now left]. }
destruct I as(ar & Member);pose proof(proj1(proj1 Gr _ Member))as Ready.
pose proof Ready as(Base & _ & _ & Contents).
exists tab,tab;split;[exact Base|split;[exact Named|]].
exists hp,ar;split;[exact Ptr|split;[exact Al|split;[exact Max|split;[exact Contents|]]]].
assert(A:apart_from(below_owns tab tab)(auth_row tab ar)).
{ intros d len c k (-> & ->) Seg;left;pose proof(proj1(instance_span s hp _ c k Ready Seg))as Low;
change(w2n tab<=w2n c)in Low;lia. }
exact(proj1(apart_as_segments _ _)A tab (w2n tab-w2n tab)(conj eq_refl eq_refl)).
Qed.

Definition local_pair_carry {F}(en:state 64 F):=forall gate written second site s xs,
lreach deleg_body en after_set_for gate ->lreach after_set_for gate site s ->
pair_setter site=true ->calls_here site(strlit "htab_set")xs ->
w2n written+88<=w2n second ->has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
authorization_tables gate written second ->authorization_tables s written second.

Theorem local_authorization_rows input ctxt s0 k en site s name key value e:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deleg_body en ->recipient_key_below en ->local_pair_carry en ->
reached deleg_body en site s ->calls_here site(strlit "htab_set")[Var Local name;key;value] ->
sender_setter site=false ->recipient_setter site=false ->(name=strlit "written" \/name=strlit "set_for") ->
setter_row_input s e(Var Local name).
Proof.
intros D start Root Keys Carry Visit Here S R Names.
assert(M:pair_setter site=true)by(destruct site;try contradiction;destruct Here as[-> ->];destruct Names as[->| ->];reflexivity).
destruct pair_local_scope as(Closed & KW & KS).
pose proof(path_code _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
pose proof(marked_delegation_lexical pair_setter en s site Closed C Visit M)as Lex.
destruct(reached_local_pair input ctxt s0 k en site s _ D Root Lex Here S R Keys)
as(gate & tab & second & P & Path & Order & Pair & First & Second).
pose proof(Carry gate tab second site s _ P Path M Here Order First Second Pair)as Live.
destruct Names as[->| ->].
- apply(pair_member_input s e tab second _ tab Live (or_introl eq_refl));unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ KW Path);exact First.
- apply(pair_member_input s e tab second _ second Live (or_intror eq_refl));unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ KS Path);exact Second.
Qed.

Lemma pair_setter_name site x key value:
calls_here site(strlit "htab_set")[x;key;value] ->pair_setter site=true ->
exists name,x=Var Local name /\(name=strlit "written" \/name=strlit "set_for").
Proof.
destruct site;cbn[calls_here];try contradiction;intros[-> ->];destruct x;try discriminate;
match goal with |- context[Var ?sc _]=>destruct sc end;try discriminate;
cbn[pair_setter];intros P;apply andb_true_iff in P as(_ & N);apply orb_true_iff in N;
eexists;split;first [reflexivity|destruct N as[N|N];apply bool_decide_spec in N;auto].
Qed.
End Qz1dc6.

Module Qz1dc7.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import Qz5e6 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1a2 Qz2ff Qz1a3 Qz50 Qz63 Qz45f Qz45b Qz945 Qz17bd Qz39b Qz31f Qz4b Qz162 Qz1853 Qz13e7 Qz17f5 Qz17e Qz1b Qz2f5 Qz1 Qz46 Qz191 Qz22.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz6c4 Qzdf8 Qz12b5 Qz1918 Qz684 Qza4 Qze85 Qz14f Qze5.
Import Qz100d.
Lemma publisher_allocation_flow {F}(s t:state 64 F) r:
mapped s ->evaluate(code_alloc,s)=(r,t) ->launch_flow r ->
exists b ls rt val z last,Qz7e.entry_call s(strlit "alloc")[Const(n2w 24)] b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let mid:=set_var(strlit "code")val(set_locals(locals s)z)in
lchild code_alloc s first_tail mid /\
evaluate(first_tail,mid)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M E Flow;unfold code_alloc in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:Qz7e.entry_call s(strlit "alloc")[Const(n2w 24)] b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool eqn:Sh in E;[|injection E as <- <-;contradiction].
apply andb_true_iff in Sh as(S & T);apply bool_decide_spec in S,T.
destruct(evaluate(first_tail,_))as[o last]eqn:Rest in E;injection E as <- <-.
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact B|split;[eapply l_cont;eassumption|split;[exact Rest|reflexivity]]]].
- injection E as <- <-;destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 M)(proj1 create_facts)Enter B Flow)as[w Bad];discriminate.
Qed.

Lemma publisher_copy_flow {F}(s t:state 64 F) r:
mapped s ->evaluate(copy_tail,s)=(r,t) ->launch_flow r ->
exists b ls rt v z mid,Qz7e.entry_call s(strlit "memcpy")copy_args b ls rt /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\state_frame mid=state_frame z /\
evaluate(code_copy,s)=(None,mid) /\evaluate(publish_code,mid)=(r,t).
Proof.
intros M E Flow;unfold copy_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(code_copy,s))as[o mid]eqn:C in E.
assert(Out:launch_flow o)by(destruct o;[injection E as <- <-;exact Flow|exact I]).
pose proof C as Run;unfold code_copy in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|injection Run as <- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as <- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call s(strlit "memcpy")copy_args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];injection Run as <- <-.
exists b,ls,rt,v,z,(set_locals(locals s)z);exact(conj Enter(conj B(conj eq_refl(conj C E)))).
- injection Run as <- <-;destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 M)(proj1(proj2 create_facts))Enter B Out)as[w Bad];discriminate.
Qed.

Lemma header_byte_then {F}(s t:state 64 F) dst i n tail r:
mapped s ->has_word s code_key dst ->i<3 ->w2n dst+23<=dimword 64 ->
evaluate(Seq(prefix_byte i n)tail,s)=(r,t) ->launch_flow r ->
exists u,evaluate(prefix_byte i n,s)=(None,u) /\evaluate(tail,u)=(r,t) /\
locals u=locals s /\globals u=globals s /\unchanged_around_bytes s u (w2n dst) 23.
Proof.
intros M D Off Fit E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(prefix_byte i n,s))as[o u]eqn:B in E.
assert(Out:launch_flow o)by(destruct o;[injection E as <- <-;exact Flow|exact I]).
assert(Done:o=None).
{ destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
- exfalso;exact(Qz12b5.storebyte_no_return _ _ _ _ _ B).
- change(tag=strlit "EvmErr")in Out;subst tag;exfalso.
exact(primitive_evm_error_free_sound _ (primitive_evm_safe_callee_sound 0) (prefix_byte i n) eq_refl s u _ (proj1 M) B). }
subst o.
assert(Addr:eval s(code_addr i)=Some(ValWord(dst+n2w i)%w)).
{ unfold code_addr;destruct(N.eqb_spec i 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact D|exact(increment_eval _ _ _ _ D)]. }
exists u;split;[exact B|split;[exact E|]].
apply(byte_write_range (code_addr i) (Const(n2w n)) s u (dst+n2w i)%w (w2n dst) 23 Addr);[rewrite frame_slot_offset by lia;lia|exact B].
Qed.

Lemma publisher_copy_range {F}(s t:state 64 F) dst:
mapped s ->has_word s code_key dst ->w2n dst+23<=dimword 64 ->evaluate(code_copy,s)=(None,t) ->
locals t=locals s /\globals t=globals s /\unchanged_around_bytes s t (w2n dst) 23.
Proof.
intros M D Room Run;destruct(returning_local_call s t None _ _ Run)as(b & ls & rt & ret & z & (vs & Args & Look & _) & Body & Frame & Loc).
change(extra.OPT_MMAP(eval s)[increment code_key(n2w 3);panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite(increment_eval s _ dst _ D)in Args.
destruct(eval s(panLang.Load One(increment(strlit "auth")(n2w 32))))as[v|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Addr:w2n(dst+n2w 3)%w=w2n dst+3)by(rewrite frame_slot_offset by lia;reflexivity).
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(copied_range en z (dst+n2w 3)%w 20 ret eq_refl eq_refl ltac:(reflexivity) ltac:(lia) Body)as Cells;pose proof(memcpy_globals en z _ (proj1 M) Body)as Globals end.
split;[exact Loc|split;[exact(eq_trans(f_equal (@globals _ _)Frame)Globals)|]].
intros a Away;change(memory(state_frame t)a=memory s a);rewrite Frame;apply Cells;lia.
Qed.

Theorem publisher_prefix {F}(s t:state 64 F) hp r:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->evaluate(code_alloc,s)=(r,t) ->launch_flow r ->
exists mid last,lreach code_alloc s publish_code mid /\has_word mid code_key hp /\
evaluate(publish_code,mid)=(r,last) /\state_frame t=state_frame last /\
heap_ptr_at mid(heap_next hp(n2w 24)) /\w2n hp+24<=w2n(heap_next hp(n2w 24))<=w2n heap_limit /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) /\
memaddrs mid=memaddrs s /\be mid=be s /\unchanged_around_bytes s mid (w2n hp) 23.
Proof.
intros M H Max Eval Flow.
destruct(publisher_allocation_flow s t r M Eval Flow)as(b & ls & rt & val & z & last & En & Alloc & Edge & Tail & End).
destruct(alloc_call_frame s z _ b ls rt val (proj1 M) En Alloc)as(dst & nb & Hd & Arg & -> & Mem & Dom & Byte & Code & Keys & Top & Fit & Cap).
pose proof(eq_trans(eq_sym H)Hd)as E;injection E as <-;injection Arg as N;subst nb.
specialize(Fit Max);change(w2n(n2w 24:word 64))with 24 in Fit.
assert(Room:w2n hp+23<=dimword 64)by(pose proof(w2n_lt(heap_next hp(n2w 24)));lia).
set(entry:=set_var code_key(ValWord hp)(set_locals(locals s)z))in *.
pose proof(lrs _ _ _ _ _ _ (lr0 _ _) Edge)as Lex.
pose proof(lreach_reached _ _ _ _ Lex)as Path.
change(reached code_alloc s first_tail entry)in Path.
assert(Dst:has_word entry code_key hp)by(unfold has_word,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(header_byte_then entry last hp 0 239 second_tail r (path_mapped _ _ _ _ M Path) Dst ltac:(lia) Room Tail Flow)
as(u0 & B0 & R0 & L0 & G0 & F0).
pose proof(reached_child _ _ _ _ _ _ Path (seq_right_run _ _ _ _ B0))as P0.
assert(D0:has_word u0 code_key hp)by(unfold has_word;rewrite L0;exact Dst).
destruct(header_byte_then u0 last hp 1 1 third_tail r (path_mapped _ _ _ _ M P0) D0 ltac:(lia) Room R0 Flow)
as(u1 & B1 & R1 & L1 & G1 & F1).
pose proof(reached_child _ _ _ _ _ _ P0 (seq_right_run _ _ _ _ B1))as P1.
assert(D1:has_word u1 code_key hp)by(unfold has_word;rewrite L1;exact D0).
destruct(header_byte_then u1 last hp 2 0 copy_tail r (path_mapped _ _ _ _ M P1) D1 ltac:(lia) Room R1 Flow)
as(u2 & B2 & R2 & L2 & G2 & F2).
pose proof(reached_child _ _ _ _ _ _ P1 (seq_right_run _ _ _ _ B2))as P2.
assert(D2:has_word u2 code_key hp)by(unfold has_word;rewrite L2;exact D1).

pose proof(path_mapped _ _ _ _ M P2)as Mu.
destruct(publisher_copy_flow u2 last r Mu R2 Flow)as(p & loc & sh & v & fin & mid & Call & Copy & Fr & Copied & Rest).
pose proof(reached_child _ _ _ _ _ _ P2 (seq_right_run _ _ _ _ Copied))as Reached.
destruct(publisher_copy_range u2 mid hp Mu D2 Room Copied)as(L & G & Fcopy).
assert(Named:has_word mid code_key hp)by(unfold has_word;rewrite L;exact D2).
assert(Gl:globals mid=globals z)by(rewrite G,G2,G1,G0;reflexivity).
pose proof(reached_byte_order _ _ _ _ Reached)as Order.
exists mid,last;split;[exact(lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ (lrs _ _ _ _ _ _ Lex (l_seqr _ _ _ _ B0))(l_seqr _ _ _ _ B1))(l_seqr _ _ _ _ B2))(l_seqr _ _ _ _ Copied))|split;[exact Named|split;[exact Rest|split;[exact End|]]]].
split;[unfold heap_ptr_at;rewrite Gl;exact Top|split;[exact(conj Fit Cap)|]].
split;[intros;rewrite Gl;auto|split;[rewrite(proj2(path_mapped _ _ _ _ M Reached)),(proj2 M);reflexivity|split;[exact Order|]]].
intros a Away;rewrite(Fcopy a Away),(F2 a Away),(F1 a Away),(F0 a Away);exact(f_equal(fun m=>m a)Mem).
Qed.

Import Qz18b7 Qz175c Qz18b4.
Theorem registered_publisher_prefix {F}(s t:state 64 F) r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence (w2n first-w2n fence) ->evaluate(code_alloc,s)=(r,t) ->launch_flow r ->
exists hp mid last,heap_ptr_at s hp /\lreach code_alloc s publish_code mid /\
has_word mid code_key hp /\evaluate(publish_code,mid)=(r,last) /\state_frame t=state_frame last /\scan mid /\
heap_ptr_at mid(heap_next hp(n2w 24)) /\w2n hp+24<=w2n(heap_next hp(n2w 24))<=w2n heap_limit /\
unchanged_around_bytes s mid (w2n hp) 23 /\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k).
Proof.
intros scan M Gr Own E Out;pose proof(proj1(proj1 Gr))as(hp & os & fs & ws0 & Ptr & A & Cap & _).
destruct(publisher_prefix s t hp r M Ptr Cap E Out)as(mid & last & At & Dst & Tail & Frame & Top & Size & Names & Dom & Byte & Mem).
exists hp,mid,last;split;[exact Ptr|split;[exact At|split;[exact Dst|split;[exact Tail|split;[exact Frame|]]]]].
split;[|exact(conj Top(conj Size (conj Mem Names)))].
refine(registered_scan_message_field s mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp _ 48
ltac:(lia) ltac:(lia) ltac:(lia) M (proj1 Gr)(proj2 Gr) Own Ptr Top (aligned_heap_next _ _) ltac:(lia) _ Dom Byte _).
- intros k InK;apply Names;destruct InK as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- intros a Fit _;exact(Mem a(or_introl Fit)).
Qed.
End Qz1dc7.

Module Qz1dc8.
Import Qzd62.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz1435 Qzd65 Qz9fd Qzc2d Qz9f7 Qz67b Qz183 Qz162 Qz46 Qzd64 Qzd63 Qz889 Qzc30 Qz6b3 Qzd66 Qz6b0 Qz6b5 Qzd76 Qzd6a Qzdb Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz3 Qz5 Qz2f5 Qz942 Qz992.
Open Scope N_scope.
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15c5 Qz15c8 Qz15bd Qz15c9 Qz143e Qz1599.
Import Qzdea Qz6ac Qz6af Qz15bc Qz1553 Qz2f5 Qz6ae Qz9fa Qz50.
Import Parameters SourceSemantics.
Import Qz39b Qz1d8c Qz15cc Qz175c Qz18b7 Qz18b4.

Import Qz1d8e Qz482 Qz484 Qze7a.
Import Qz31f Qz1d8f Qz6c4 Qz196 Qz34b.
Import asm.
Import panLang.
Import Qz19b Qz1da6 Qz1d8d Qz481 Qze5 Qz67a Qz67d Qz2a0.
Import extra.
Import Qz1d90 Qz1da7 Qz1853 Qz5c4.
Import Qz1c8 Qzdf8 Qz1da9 Qz18c6 Qz464.
Import Qz1dab.
Import Qz1dac Qz45f Qz9ff.
Local Opaque evaluate guest_table.
Definition authorizations_loop:prog 64:=match after_set_for with Dec _ _ _ (Dec _ _ _ (Dec _ _ _ (Seq loop _)))=>loop|_=>Skip end.
Definition te_read n:exp 64:=panLang.Load One(increment(strlit "te")(n2w n)).
Example authorization_loop_shape:after_set_for=
Dec(strlit "auths")One(te_read 144)(Dec(strlit "n")One(te_read 152)(Dec(strlit "i")One(Const(n2w 0))
(Seq authorizations_loop (panLang.Return(Const(n2w 0)))))).
Proof. reflexivity. Qed.
Local Opaque authorizations_loop.

Theorem authorization_loop_cut {F}(s t:state 64 F)raised ret
bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\index_message_separation u msg in
mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s authorization_msg=Some(ValWord msg) ->
ordinary_recipient_cells s msg bs ->evaluate(deleg_body,s)=(preparation_outcome raised ret,t) ->
exists written second stop head last te ben auths count r,heap_ptr_at s written /\sourceBase<=w2n written /\w2n written+88<=w2n second /\
table_state_in head prefix_base written 20 24 second /\created_table head second stop 20 24 /\scan head /\written_frame s head written /\
reached deleg_body s authorizations_loop head /\evaluate(authorizations_loop,head)=(r,last) /\launch_flow r /\clock t<=clock last /\state_frame t=state_frame last /\
gas_cell s msg 8=Word te /\gas_cell s msg 0=Word ben /\gas_cell head te 144=Word auths /\gas_cell head te 152=Word count /\
has_word head(strlit "written")written /\has_word head(strlit "set_for")second /\
has_word head(strlit "msg")msg /\has_word head(strlit "te")te /\has_word head(strlit "benv")ben /\
has_word head(strlit "auths")auths /\has_word head(strlit "n")count /\has_word head(strlit "i")(n2w 0).
Proof.
intros scan M Gr Own Rd Rec Run.
destruct(fresh_authorization_pair deleg_body s s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec (reached_root _ _) Run)
as(tab & second & stop & gate & outer & te & ben & H & Base & Order & St & New & Sg & Fg & Site & Tail & Frame & Tv & Bv & W & Sf & Lm & Lt & Lb).
rewrite authorization_loop_shape in Site,Tail.
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ Site Tail)as(auths & u & ReadA & At1 & R1 & F1).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At1 R1)as(count & v & ReadN & At2 & R2 & F2).
destruct(finished_word_decl _ _ _ _ _ _ _ _ _ At2 R2)as(i & last & I & At3 & R3 & F3).
injection I as <-.
match type of R3 with evaluate(_,?x)=_=>set(head:=x)in * end.
assert(At:reached deleg_body s authorizations_loop head)by(eapply reached_child;[exact At3|apply seq_left_run]).
rewrite evaluate_eqn in R3;cbn[evaluate_body]in R3;rewrite fix_clock_evaluate in R3.
destruct(evaluate(authorizations_loop,head))as[r z]eqn:E.
assert(Exit:launch_flow r /\state_frame t=state_frame z).
{ destruct r as[r|];[injection R3 as -> <-;destruct raised;split;first [reflexivity|exact Logic.I|congruence]|].
rewrite evaluate_eqn in R3;cbn[evaluate_body eval]in R3;destruct(_ <=? _)in R3;[|destruct raised;discriminate R3].
injection R3 as _ <-;split;[exact Logic.I|rewrite Frame,F1,F2,F3;reflexivity]. }
destruct Exit as(Flow & Finish).
assert(Time:clock t<=clock z)by(pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;exact T).
destruct(frame_operand_cell _ _ _ _ ReadA)as(a & La & A);change(has_word gate(strlit "te")a)in La;unfold has_word in La,Lt;rewrite Lt in La;injection La as <-.
destruct(frame_operand_cell _ _ _ _ ReadN)as(a & La & Nn);unfold has_word in La;cbn[set_var set_locals locals]in La;rewrite FLOOKUP_UPDATE,Lt in La;injection La as <-.
assert(Sh:scan head)by(exact(registered_scan_same_data gate head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns (path_mapped _ _ _ _ M Site)
eq_refl eq_refl eq_refl eq_refl Own Sg)).
exists tab,second,stop,head,z,te,ben,auths,count,r.
split;[exact H|split;[exact Base|split;[exact Order|split;[exact St|split;[exact New|split;[exact Sh|split;[exact Fg|]]]]]]].
split;[exact At|split;[exact E|split;[exact Flow|split;[exact Time|split;[exact Finish|split;[exact Tv|split;[exact Bv|split;[exact A|split;[exact Nn|]]]]]]]]].
unfold has_word in *;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption || reflexivity.
Qed.
End Qz1dc8.

Module Qz1dc9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf2e Qz461 Qz466 Qz51 Qz2ff Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3.
Open Scope N_scope.

Import Qz18c0 Qz4b3 Qz464 Qz52 Qz5 Qz3 Qz9ff Qz45f Qz45b Qz12c7 Qzdf8 Qz1a2.
Local Opaque evaluate guest_table guestAst.


Import Qz6c4 Qz1dc8.
Import Qz195d Qz100d.
Definition authorization_writer (f:funname):bool:=existsb (fun g=>bool_decide(f=g))
(List.map strlit ["recover_authority";"warm_address";"validate_authorization_checks";"account_exists";
"charge_state_gas";"charge_gas";"htab_set";"get_pre_state_account";"get_code";"set_code";"increment_nonce"]).
End Qz1dc9.

Module Qz1dca.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf2e Qz461 Qz466 Qz51 Qz2ff Qz17 Qz1d Qz19d Qz7e Qz31f Qz1a3.
Open Scope N_scope.

Import Qz18c0 Qz4b3 Qz464 Qz52 Qz5 Qz3 Qz9ff Qz45f Qz45b Qz12c7 Qzdf8 Qz1a2.
Local Opaque evaluate guest_table guestAst.


Import Qz6c4 Qz1dc8.

Import Qz46c Qz1dc7 Qz46.
Definition insert_before_publication:prog 64:=Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "set_for");Var Local(strlit "authority");Const(n2w 1)].
Example publisher_parent:sole_parent alloc_code_mark (Seq insert_before_publication code_alloc).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem publisher_identified {F}(start s:state 64 F) q:
code start=guest_table ->reached Qz1d.entry_call start q s ->alloc_code_mark q=true ->q=code_alloc.
Proof.
intros C At Pass;destruct(recover_sole_parent _ _ _ _ _ publisher_parent C At Pass)as(u & Site & Child).
inversion Child;subst;try reflexivity;discriminate Pass.
Qed.
End Qz1dca.

Module Qz1dcb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz195d Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Definition pair_leaf(q:prog 64):=alloc_code_mark q || pure_statement q.
Definition pair_callee f:=authorization_writer f || arithmetic_reader 8 f.



Lemma pair_same_data {F}(s t:state 64 F)written second:
w2n written<=w2n second ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
authorization_tables s written second ->authorization_tables t written second.
Proof.
intros Order Data Dom Byte Pair;pose proof Pair as(hp & a & b & H & A & Cap & _).
assert(G:globals t=globals s)by exact(f_equal snd Data).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G;exact H).
exact(authorization_tables_frame s t written second hp hp Pair H Top A ltac:(lia) Dom Byte
(fun c _ _=>f_equal(fun m=>m c)(f_equal fst Data))Order).
Qed.




Lemma pair_phrase_rules {F}(start en:state 64 F) root written second:
mapped start ->reached Qz1d.entry_call start root en ->w2n written<=w2n second ->
let P:=fun t:state 64 F=>authorization_tables t written second in
(forall site f xs,authorization_writer f=true ->calls_here site f xs ->
preserves_lexical_invocation root en P site f xs) ->
(forall q,pair_leaf q=true ->ProofBatch0063.Qz1233.preserves_lexical_phrase root en P q) /\
(forall q f args,pair_callee f=true ->calls_here q f args ->preserves_lexical_invocation root en P q f args).
Proof.
intros M At Order P Writers;pose proof(path_mapped _ _ _ _ M At)as Mg;split.
- intros q Leaf x o t Lex Live Run Flow;pose proof(lreach_reached _ _ _ _ Lex)as Visit;pose proof(path_mapped _ _ _ _ Mg Visit)as Mx.
apply orb_true_iff in Leaf as[Code|Pure].
+ pose proof(publisher_identified start x q (proj1 M)(reached_trans _ _ _ _ _ _ At Visit)Code)as ->.
pose proof Live as(hp & a & b & H & Al & Max & _).
destruct(publisher_prefix x t hp o Mx H Max Run Flow)as(mid & last & Sub & Name & Pub & End & Top & Size & _ & Dom & Byte & Mem).
assert(Lm:P mid).
{ apply(authorization_tables_frame x mid written second hp _ Live H Top (aligned_heap_next _ _) ltac:(lia) Dom Byte);[intros;apply Mem;left;lia|lia]. }
pose proof(join_lexical_paths _ _ _ _ _ _ Lex Sub)as Within.
assert(Final:P last).
{ refine(mapped_lexical_check publish_code mid P(fun _=>false) authorization_writer
(path_mapped _ _ _ _ Mx(lreach_reached _ _ _ _ Sub))
(fun x y _=>pair_same_data x y written second ltac:(lia)) _ _ _ o last Lm Pub Flow).
- intros p Bad;discriminate Bad.
- intros p f args Write Call u body loc sh r v V Inv Enter E Out;
exact(Writers p f args Write Call u body loc sh r v(join_lexical_paths _ _ _ _ _ _ Within V)Inv Enter E Out).
- vm_compute;reflexivity.
}
exact(pair_same_data last t written second ltac:(lia)(f_equal (@memory_globals _) End)
(f_equal (@memaddrs _ _) End)(f_equal (@be _ _) End)Final).
+ destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(pair_same_data x t written second ltac:(lia)(arithmetic_read_only_sound no_reads no_reads_sound q Pure x t o (proj1 Mx)Run)D B Live).
- intros q f args Allow Call;apply orb_true_iff in Allow as[Write|Read];[exact(Writers q f args Write Call)|].
intros x body ls rt r z Lex Live (vs & Args & Look & _) Run _;pose proof(lreach_code _ _ _ _ (proj1 Mg)Lex)as C.
rewrite C in Look;destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(pair_same_data x z written second ltac:(lia)(arithmetic_reader_sound 8 f Read _ _ _ _ Look (set_locals ls(dec_clock x)) z r C Run)D B Live).
Qed.
End Qz1dcb.

Module Qz1dcc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Example charge_heap_check:forallb(entry_ok(strlit "heap_ptr")fee_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1dcc.

Module Qz1dcd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qzfb8 Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefd Qz657 Qzd6c Qz17c2 Qz51 Qz50 Qz1250 Qz5 Qz7e Qzd78 Qz9fa Qz19d.
Import lemmas.
Import Qz19f7 Qzf0b Qzd66 Qzc30 Qz183 Qz6b0 Qz889 Qzd6b Qz1627 Qze7e Qz481 Qz482 Qz1247.

Import Qz1c93 Qz316 Qz319 Qz43b Qz31c Qz31a Qz31f Qz1840 Qz5dd Qz78e Qz40a Qz1ad Qz2f4 Qz431 Qz43c Qz1233 Qz100d Qz2ff Qz1a3 Qz7e.

Example recovery_frontier_checks:
check_marks [] recovery_body=true /\ writes_other_heap recovery_body=true /\
excludes_site mem_init_mark after_memory_init recovery_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem recovery_heap_frontier {F}(s t:state 64 F) hp out:
code s=guest_table ->base_addr s=n2w sourceBase ->heap_ptr_at s hp ->
sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(recovery_body,s)=(out,t) ->heap_resumes out ->
exists top,heap_ptr_at t top /\ aligned 3 top /\ w2n hp<=w2n top<=w2n heap_limit.
Proof.
intros C Base H Low A Cap Run Resume.
destruct recovery_frontier_checks as(Marks & Pure & No).
assert(Init:heap_in_range s).
{ exists hp;split;[exact H|split;[exact Low|split;[exact Cap|exact A]]]. }
assert(Rel:releases_in_range_from recovery_body s 0).
{ apply(all_release_values_valid recovery_body s C Marks);intros lower Old key sh tail st Visit Bound.
exact(reached_heap_observer recovery_body s lower C Base Old Init Pure _ st Visit eq_refl Bound). }
destruct(heap_run_post recovery_body s 0 C Base Rel (recovery_body,s) (reached_root _ _)Pure _ t Run Resume (N.le_0_l _)Init)
as(top & Top & _ & _ & Al).
assert(Floor:allocated_through (w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(resuming_marked_heap_floor _ _ _ _ _ C Marks Pure No Floor Run Resume)as(h & Ptr & Size).
rewrite Top in Ptr;injection Ptr as <-;exists top;auto.
Qed.

Definition recovery_old_cells {F} root(gate:state 64 F)site xs written second:=
forall u b ls rt out t hp,lreach root gate site u ->
Qz7e.entry_call u(strlit "recover_authority")xs b ls rt ->
authorization_tables u written second ->heap_ptr_at u hp ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->
forall cell,w2n written<=w2n cell ->w2n cell+8<=w2n hp ->memory t cell=memory u cell.

Theorem recovery_pair_invocation {F} root(gate:state 64 F)site xs written second:
mapped gate ->base_addr gate=n2w sourceBase ->w2n written<=w2n second ->
recovery_old_cells root gate site xs written second ->
preserves_lexical_invocation root gate(fun t=>authorization_tables t written second)site(strlit "recover_authority")xs.
Proof.
intros M Base Order Cells u b ls rt out t Path Pair Enter Run Good.
pose proof(lreach_reached _ _ _ _ Path)as At.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Enter)as Id.
change(b=recovery_body)in Id;subst b.
pose proof Pair as(hp & a & d & H & A & Cap & Group).
pose proof(proj1(proj1(proj1 Group _ (or_introl eq_refl))))as BaseW.
change(sourceBase<=w2n written)in BaseW.
pose proof(authorization_tables_floor u written second hp Pair H)as Floor.
assert(Res:heap_resumes out)by(destruct out as[[| | | |v|tag err|event]|];cbn in *;tauto).
destruct(recovery_heap_frontier (set_locals ls(dec_clock u)) t hp out (proj1 Mu)
(eq_trans(path_base_address _ _ _ _ At)Base) H ltac:(lia) A Cap Run Res)as(top & Top & Al & Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(authorization_tables_frame u t written second hp top Pair H Top Al Size D B
(Cells u _ ls rt out t hp Path Enter Pair H Run Good)Order).
Qed.
End Qz1dcd.

Module Qz1dce.
Import Qzd62.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz1853 Qz1d90 Qz6af Qz9fd Qzc2d Qzd60 Qz9f7 Qz67b Qz5c4 Qz162 Qz4b Qz46.
Open Scope N_scope.

Import Qz1c93 Qz1c92 Qz3 Qz1 Qz7e Qzd65 Qz17 Qz1d Qz19d Qz2ff Qz66d.

Definition with_authority (owns:word 64->N->Prop) (key b:word 64) n :=
owns b n \/ (b=key /\ n=24).




Theorem set_from_recovered_query {F}(s t:state 64 F) hp owns prefix row suffix key value ret:
instance_group s hp (with_authority owns key)(prefix++row::suffix) ->
List.NoDup(map table_address(prefix++row::suffix)) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
88<=w2n key ->w2n key+24<=w2n hp ->table_bytes row=20 ->
(forall a,query_words key 20 a ->contained_word key 24 a) ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
instance_group t stop (with_authority owns key)(prefix++replace_arrays row new::suffix) /\
forall b n a,other_segments (with_authority owns key)(prefix++suffix)b n ->
contained_word b n a ->memory t a=memory s a.
Proof.
intros Group Unique Bounds Base Room Width Query Hp Al Cap M Tab K V Run.
apply(set_group_member s t hp (with_authority owns key) prefix row suffix key value ret Group Unique).
- intros b n [Owned|(-> & ->)];[exact(Bounds b n Owned)|lia].
- intros cell Q;exists key,24;split;[left;right;auto|apply Query;rewrite <-Width;exact Q].
- rewrite Width;pose proof(w2n_lt hp);lia.
- exact Hp.
- exact Al.
- exact Cap.
- exact M.
- exact Tab.
- exact K.
- exact V.
- exact Run.
Qed.
End Qz1dce.

Module Qz1dcf.
Import Qzd62.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz1853 Qz1d90 Qz6af Qz9fd Qzc2d Qzd60 Qz9f7 Qz67b Qz5c4 Qz162 Qz4b Qz46.
Open Scope N_scope.

Import Qz1c93 Qz1c92 Qz3 Qz1 Qz7e Qzd65 Qz17 Qz1d Qz19d Qz2ff Qz66d.

Import Qz1dce Qz66e Qz1d91.


Theorem set_with_peer {F}(s t:state 64 F) hp owns row peer key value ret:
instance_group s hp owns[row;peer] ->table_address row<>table_address peer ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
88<=w2n key ->w2n key+24<=w2n hp ->table_bytes row=20 ->
(forall b n,instance_segments row b n ->segment_apart key 24 b n) ->
(forall a,query_words key 20 a ->contained_word key 24 a) ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->mapped s ->
has_word s(strlit "t")(table_address row) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top a,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
instance_group t top owns[replace_arrays row a;peer] /\
forall b n c,other_segments owns [peer] b n ->contained_word b n c ->memory t c=memory s c.
Proof.
intros(Items & Apart) Ne Bounds Low High Width KeySafe Query Hp Al Cap M Tab K V Run.
set(Y:=other_segments owns [peer]).
destruct(Items row (or_introl eq_refl))as(R & Safe).
destruct(Items peer (or_intror(or_introl eq_refl)))as(P & PSafe).
assert(PeerFit:forall b n,instance_segments peer b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n Seg;destruct P as(B & _ & S & Ct);exact(table_contents_segments _ _ _ _ _ _ Ct B S b n Seg). }
assert(YFit:forall b n,Y b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [O|(p & [<-|[]] & S)];[exact(Bounds b n O)|exact(PeerFit b n S)]. }
assert(Single:instance_group s hp (with_authority Y key) [row]).
{ split;[|intros p q [<-|[]][<-|[]] N;contradiction].
intros p [<-|[]];split;[exact R|];intros b n c k [[O|(p & [<-|[]] & S)]|(-> & ->)] C.
- exact(Safe b n c k O C).
- exact(Apart row peer(or_introl eq_refl)(or_intror(or_introl eq_refl))Ne b n c k S C).
- exact(KeySafe c k C). }
destruct(set_from_recovered_query s t hp Y [] row [] key value ret Single
ltac:(constructor;[intros []|constructor]) YFit Low High Width Query Hp Al Cap M Tab K V Run)
as(top & a & Top & AlTop & Span & G & Keep).
assert(Frame:forall b n c,Y b n ->contained_word b n c ->memory t c=memory s c).
{ intros b n c O C;exact(Keep b n c (or_introl(or_introl O)) C). }
destruct(proj1 G _ (or_introl eq_refl))as(New & NewTableApart).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Pnew:instance_ready t top peer).
{ destruct P as(B & W & S & Ct);split;[exact B|split;[exact W|split;[exact S|]]].
refine(table_contents_frame s t hp top _ _ _ (table_lanes peer) _ Ct(proj1 Span) W eq_refl D Byte _).
intros b n c Seg C;apply(Frame b n c);[right;exists peer;exact(conj (or_introl eq_refl) Seg)|exact C]. }
assert(Cross:apart_from(instance_segments peer)(replace_arrays row a)).
{ intros b n c k S C;apply(NewTableApart b n c k);[left;right;exists peer;exact(conj (or_introl eq_refl) S)|exact C]. }
exists top,a;split;[exact Top|split;[exact AlTop|split;[exact Span|split;[|exact Frame]]]].
split.
- intros r [<-|[<-|[]]];[split;[exact New|]|exact(conj Pnew PSafe)].
intros b n c k O C;exact(NewTableApart b n c k (or_introl(or_introl O)) C).
- intros p q [<-|[<-|[]]][<-|[<-|[]]] Different;try contradiction;[exact Cross|exact(apart_instances _ _ Cross)].
Qed.

Lemma flip_pair {F}(s:state 64 F)hp owns a b:
instance_group s hp owns[a;b] ->instance_group s hp owns[b;a].
Proof. apply same_table_members;cbn;tauto. Qed.

Theorem set_selected_authorization {F}(s t:state 64 F) hp (X extra:word 64->N->Prop) written second a b tab key ret:
let kept:=fun base len=>X base len \/ extra base len in
instance_group s hp kept[auth_row written a;auth_row second b] ->
(forall p k,kept p k ->88<=w2n p /\24<=k /\w2n p+k<=w2n hp) ->
written<>second ->(tab=written \/tab=second) ->88<=w2n key ->w2n key+24<=w2n hp ->
(forall row,instance_ready s hp row ->table_address row=tab -> forall p k,instance_segments row p k ->segment_apart key 24 p k) ->
(forall c,query_words key 20 c ->contained_word key 24 c) ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")(n2w 1) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists top a1 b1,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
instance_group t top kept[auth_row written a1;auth_row second b1] /\
forall p k c,X p k ->contained_word p k c ->memory t c=memory s c.
Proof.
intros kept Gr Fits Ne [->| ->] Low High Away Query H Al Cap M Tab K V Run.
- destruct(set_with_peer s t hp kept (auth_row written a)(auth_row second b)key (n2w 1)ret Gr Ne Fits Low High eq_refl
(Away _ (proj1(proj1 Gr _ (or_introl eq_refl)))eq_refl) Query H Al Cap M Tab K V Run)as(top & a1 & T & A & Bound & Pair & Frame).
exists top,a1,b;split;[exact T|split;[exact A|split;[exact Bound|split;[exact Pair|]]]].
intros p k c O C;exact(Frame p k c (or_introl(or_introl O)) C).
- destruct(set_with_peer s t hp kept (auth_row second b)(auth_row written a)key (n2w 1)ret (flip_pair _ _ _ _ _ Gr)
ltac:(change(second<>written);congruence) Fits Low High eq_refl
(Away _ (proj1(proj1 Gr _ (or_intror(or_introl eq_refl))))eq_refl) Query H Al Cap M Tab K V Run)as(top & b1 & T & A & Bound & Pair & Frame).
exists top,a,b1;split;[exact T|split;[exact A|split;[exact Bound|split;[exact(flip_pair _ _ _ _ _ Pair)|]]]].
intros p k c O C;exact(Frame p k c (or_introl(or_introl O)) C).
Qed.
End Qz1dcf.

Module Qz1dd0.
Import Qzd62.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz1853 Qz1d90 Qz6af Qz9fd Qzc2d Qzd60 Qz9f7 Qz67b Qz5c4 Qz162 Qz4b Qz46.
Open Scope N_scope.

Import Qz1c93 Qz1c92 Qz3 Qz1 Qz7e Qzd65 Qz17 Qz1d Qz19d Qz2ff Qz66d.


Import extra.
Import Qz1a2 Qz1dc8 Qz654 Qz101c Qz93e Qz100d Qz31f Qz22.

Definition delegation_insert_args (name:mlstring):list(exp 64):=
[Var Local name;Var Local(strlit "authority");Const(n2w 1)].
Example delegation_insert_sites:
allcalls(strlit "htab_set")authorizations_loop=
[delegation_insert_args(strlit "written");delegation_insert_args(strlit "set_for")].
Proof. vm_compute;reflexivity. Qed.
Example delegation_table_locals:
forallb(fun k=>keeps_local k authorizations_loop &&nobind k authorizations_loop)
[strlit "written";strlit "set_for"]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem delegation_setter_operands {F}(head u:state 64 F) q args body ls rt written second:
mapped head ->has_word head(strlit "written")written ->has_word head(strlit "set_for")second ->
lreach authorizations_loop head q u ->calls_here q(strlit "htab_set")args ->
Qz7e.entry_call u(strlit "htab_set")args body ls rt ->
let call:=set_locals ls(dec_clock u) in
body=function_body guestFn_htab_set /\
exists tab key,(tab=written \/tab=second) /\has_word u(strlit "authority")key /\
has_word call(strlit "t")tab /\has_word call(strlit "key")key /\has_word call(strlit "value")(n2w 1).
Proof.
intros M W S Lex Here (vs & Args & Look & Tick) call.
pose proof(lreach_code _ _ _ _ (proj1 M) Lex)as C.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C setter_decl Look)as ->;split;[reflexivity|].
rewrite C in Look;destruct(setter_lookup_words _ _ _ Look)as(tab & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ Lex Here)as In;rewrite delegation_insert_sites in In.
assert(Slots:forall k,List.In k [strlit "written";strlit "set_for"] ->FLOOKUP(locals u)k=FLOOKUP(locals head)k).
{ intros k I;exact(lreach_lkeep k _ _ _ _ (proj1(forallb_forall _ _)delegation_table_locals k I) Lex). }
assert(Operands:forall name,args=delegation_insert_args name ->
has_word u name tab /\has_word u(strlit "authority")key /\val=n2w 1).
{ intros name ->.
destruct(mmap_nth _ _ _ 0%nat _ Args eq_refl)as(x & [= <-] & A).
destruct(mmap_nth _ _ _ 1%nat _ Args eq_refl)as(y & [= <-] & B).
destruct(mmap_nth _ _ _ 2%nat _ Args eq_refl)as(z & [= <-] & D).
injection D as Eq;exact(conj A(conj B(eq_sym Eq))). }
exists tab,key;destruct In as[Eq|[Eq|[]]];destruct(Operands _ (eq_sym Eq))as(LocalTab & Auth & ->).
all: split;[|exact(conj Auth(conj T(conj K V)))].
- left;unfold has_word in W,LocalTab;rewrite(Slots _ (or_introl eq_refl)),W in LocalTab;injection LocalTab as EqTab;exact(eq_sym EqTab).
- right;unfold has_word in S,LocalTab;rewrite(Slots _ (or_intror(or_introl eq_refl))),S in LocalTab;injection LocalTab as EqTab;exact(eq_sym EqTab).
Qed.

Import Qz1dce Qz1d91 Qz974 Qz45b Qz45f.
End Qz1dd0.

Module Qz1dd1.
Import Qzd62.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz1853 Qz1d90 Qz6af Qz9fd Qzc2d Qzd60 Qz9f7 Qz67b Qz5c4 Qz162 Qz4b Qz46.
Open Scope N_scope.

Import Qz1c93 Qz1c92 Qz3 Qz1 Qz7e Qzd65 Qz17 Qz1d Qz19d Qz2ff Qz66d.

Import Qz1dce Qz66e Qz1d91.


Import Qzefa Qz1444 Qzdb.
Definition authorization_array_end {F}(s:state 64 F) tab:=
let a:=table_arrays_at(read_table_instance s tab) in w2n(array_order a)+(array_capacity a+1)*8.

Lemma authorization_array_end_bounded {F}(s:state 64 F) hp row:
instance_ready s hp row ->authorization_array_end s (table_address row)<=w2n hp.
Proof.
intros R;unfold authorization_array_end;rewrite(read_reusable_instance s hp row(fresh_instance_is_reusable _ _ _ R)).
destruct R as(_ & _ & _ & _ & _ & _ & _ & Bound & _);exact Bound.
Qed.

Lemma authorization_array_end_frame {F}(s t:state 64 F) tab:
gas_cell t tab 48=gas_cell s tab 48 ->gas_cell t tab 80=gas_cell s tab 80 ->
authorization_array_end t tab=authorization_array_end s tab.
Proof.
intros Ord Cap;unfold authorization_array_end,read_table_instance,read_table_word;cbn[table_arrays_at array_order array_capacity array_half];now rewrite Ord,Cap.
Qed.

Lemma authorization_array_end_apart {F}(s:state 64 F) hp row key:
instance_ready s hp row ->authorization_array_end s (table_address row)<=w2n key ->
forall p k,instance_segments row p k ->segment_apart key 24 p k.
Proof.
intros R End p k Seg;unfold authorization_array_end in End;rewrite(read_reusable_instance s hp row(fresh_instance_is_reusable _ _ _ R))in End.
assert(AtKey:instance_ready s key row).
{ destruct R as(Base & Width & Stride & Min & Ks & Ns & Ord & Size & Shape).
exact(conj Base(conj Width(conj Stride(conj Min(conj Ks(conj Ns(conj Ord(conj End Shape)))))))). }
right;exact(proj2(instance_span s key row p k AtKey Seg)).
Qed.
End Qz1dd1.

Module Qz1dd2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz159 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Ast.
Import Qz67 Qz18d Qz65 Qz17 Qzd7 Qz131 Qz49.
Definition fixed_len_cell:=Op asm.Add[Var Local(strlit "arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)]:exp 64.
Lemma fixed_len_address {F}(s:state 64 F) arr idx:has_word s(strlit "arr")arr ->has_word s(strlit "i")idx ->
eval s fixed_len_cell=Some(ValWord(slice_address arr idx+n2w 8)%w).
Proof.
intros A I;cbn [fixed_len_cell eval extra.OPT_MMAP];rewrite A,I;unfold slice_address,indexed_word.
change(Some(ValWord(arr+(idx*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
Qed.
Lemma fixed_address_slice {F}(s t:state 64 F) arr idx p n width hi ret:
mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")idx ->has_word s(strlit "width")width ->
descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->
evaluate(function_body guestFn_tx_fixed_bytes,s)=(Some(panSem.Return ret),t) ->
exists address,ret=ValWord address /\w2n p<=w2n address /\w2n address+w2n width<=hi.
Proof.
intros M A I Width (P & N) Fit High Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & z & fin & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One fixed_len_cell]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16))) as[v|] eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One fixed_len_cell)) as[w|] eqn:S in Args;[injection Args as <-|discriminate Args].
destruct(scalar_load_word _ _ _ R) as(a & ->);destruct(scalar_load_word _ _ _ S) as(b & ->).
pose proof(read_cell_word _ _ _ _ (indexed_eval s _ _ _ _ 16 A I) R) as W;change(memory s(slice_address arr idx)=panSem.Word a) in W;rewrite P in W;injection W as <-.
pose proof(read_cell_word _ _ _ _ (fixed_len_address s arr idx A I) S) as W;rewrite N in W;injection W as <-.
rewrite(proj1 M) in Look;destruct(item_slice_contained p n val hi (guest_item_slice p n pc ls rt (dec_clock s) z val M Look Call) Fit High)
as(flag & addr & size & total & -> & Low & Size & Pos & End & Range).
destruct(after_raise_guard _ _ _ _ _ _ _ Body) as(_ & Next);destruct(after_raise_guard _ _ _ _ _ _ _ Next) as(G & Done).
lazymatch type of Done with evaluate(_,?st)=_ =>set(en:=st) in * end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))
by(unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Wi:has_word en(strlit "width")width) by(apply bind_other;[discriminate|exact Width]).
pose proof(returned_expression _ _ _ _ Done) as V;cbn [eval] in V;rewrite It in V;change(Some(ValWord addr)=Some ret) in V;injection V as <-.
cbn [eval] in G;rewrite It,Wi in G;cbn [ValWord word_cmp] in G;destruct(decide(size=width)) as[->|Ne];[exists addr;auto|].
change(Some(ValWord(if negb(bool_decide(size=width)) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64))) in G.
destruct(bool_decide(size=width)) eqn:Z in G;[apply bool_decide_spec in Z;contradiction|discriminate G].
Qed.
Lemma address_from_descriptor_table {F}(s t:state 64 F) arr count lo hi j (tab:word 64) ret:
mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->has_word s(strlit "width")(n2w 20) ->
bounded_descriptors s arr count lo hi ->j<count ->hi+7<=w2n tab ->
evaluate(function_body guestFn_tx_fixed_bytes,s)=(Some(panSem.Return ret),t) ->
exists key,ret=ValWord key /\lo<=w2n key /\w2n key+27<=w2n tab.
Proof.
intros M A I W Rows J End Run;destruct(Rows j J) as(p & n & Row & L & _ & Room).
destruct(fixed_address_slice s t arr _ p n(n2w 20) hi ret M A I W Row Room ltac:(pose proof(w2n_lt tab);lia) Run) as(k & -> & Low & Fit).
change(w2n(n2w 20:word 64)) with 20 in Fit;exists k;repeat split;lia.
Qed.
End Qz1dd2.

Module Qz1dd3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz159 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Ast.
Import Qz67 Qz18d Qz65 Qz17 Qzd7 Qz131 Qz49.
Import Qz1dd2.
Lemma optional_recipient_slice {F}(s t:state 64 F) arr idx p n hi ret:
mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")idx ->
descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->
evaluate(function_body guestFn_tx_to_item,s)=(Some(panSem.Return ret),t) ->
exists key,ret=ValWord key /\(key=n2w 0 \/ w2n p<=w2n key /\w2n key+20<=hi).
Proof.
intros M A I (P & N) Fit High Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & val & z & fin & Args & Look & Call & Body & ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One fixed_len_cell]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16))) as[v|] eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One fixed_len_cell)) as[w|] eqn:S in Args;[injection Args as <-|discriminate Args].
destruct(scalar_load_word _ _ _ R) as(a & ->);destruct(scalar_load_word _ _ _ S) as(b & ->).
pose proof(read_cell_word _ _ _ _ (indexed_eval s _ _ _ _ 16 A I) R) as W;change(memory s(slice_address arr idx)=panSem.Word a) in W;rewrite P in W;injection W as <-.
pose proof(read_cell_word _ _ _ _ (fixed_len_address s arr idx A I) S) as W;rewrite N in W;injection W as <-.
rewrite(proj1 M) in Look;destruct(item_slice_contained p n val hi (guest_item_slice p n pc ls rt (dec_clock s) z val M Look Call) Fit High)
as(flag & addr & size & total & -> & Low & Size & Pos & End & Range).
destruct(after_raise_guard _ _ _ _ _ _ _ Body)as(_ & Next).
lazymatch type of Next with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))
by(unfold en;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(Seq _ _)) in Next;cbn[evaluate_body]in Next;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Next.
assert(Test:eval en(Cmp Equal(RField 2(Var Local(strlit "it")))(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(size=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite It;reflexivity. }
cbn[evaluate_body]in Next;rewrite Test in Next.
destruct(bool_decide(size=n2w 0))eqn:Zero in Next;cbn[ValWord negb]in Next.
- rewrite(evaluate_eqn(panLang.Return _))in Next;cbn[evaluate_body eval]in Next;destruct(_<=?_)in Next;[injection Next as <- _|discriminate];exists(n2w 0);auto.
- rewrite(evaluate_eqn panLang.Skip)in Next;cbn[evaluate_body]in Next.
destruct(after_raise_guard _ _ _ _ _ _ _ Next)as(G & Done).
pose proof(returned_expression _ _ _ _ Done)as V;cbn[eval]in V;rewrite It in V;change(Some(ValWord addr)=Some ret)in V;injection V as <-.
cbn[eval]in G;rewrite It in G;cbn[ValWord word_cmp]in G.
change(Some(ValWord(if negb(bool_decide(size=n2w 20)) then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
destruct(bool_decide(size=n2w 20))eqn:W in G;[apply bool_decide_spec in W;subst size|discriminate].
exists addr;split;[reflexivity|right;change(w2n(n2w 20:word 64))with 20 in *;lia].
Qed.
Theorem decoded_recipient_range {F}(s t:state 64 F) arr count lo hi j (tab:word 64) ret p:
mapped s ->has_word s(strlit "arr")arr ->has_word s(strlit "i")(n2w j) ->
bounded_descriptors s arr count lo hi ->j<count ->hi+7<=w2n tab ->
(p=function_body guestFn_tx_to_item \/(p=function_body guestFn_tx_fixed_bytes /\has_word s(strlit "width")(n2w 20))) ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists key,ret=ValWord key /\(key=n2w 0 \/lo<=w2n key /\w2n key+27<=w2n tab).
Proof.
intros M A I Rows J End [->|(-> & Width)] Run.
- destruct(Rows j J)as(ptr & n & Row & Low & _ & Room).
destruct(optional_recipient_slice s t arr _ ptr n hi ret M A I Row Room ltac:(pose proof(w2n_lt tab);lia) Run)as(key & -> & [Null|(L & Bound)]).
+ exists key;auto.
+ exists key;split;[reflexivity|right;lia].
- destruct(address_from_descriptor_table s t arr count lo hi j tab ret M A I Width Rows J End Run)as(key & -> & L & Bound);exists key;auto.
Qed.
End Qz1dd3.

Module Qz1dd4.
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
Import Qz7e Qz1d Qz5 Qz3 Qz19d Qz248 Qz3c Qz1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1820 Qz191.
Theorem normal_cut_prefix {F} early late p q:first_before early late p=Some q ->
forall(s t:state 64 F),evaluate(before_mark late p,s)=(None,t) ->
exists u last,caller_path early q u p s /\evaluate(before_mark late q,u)=(None,last) /\memory t=memory last /\clock t=clock last.
Proof.
induction p;intros Found st0 t Run;cbn [first_before]in Found;
match type of Found with context[if ?v then _ else _]=>destruct v eqn:Here in Found end;
try solve[injection Found as <-;exists st0,t;split;[apply at_mark;exact Here|auto]].
all:match type of Found with context[if ?v then _ else _]=>destruct v eqn:Late in Found end;try discriminate Found.
all:cbn [before_mark]in Run;rewrite Late in Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
- destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run].
destruct(evaluate(before_mark late p,_))as[r z]eqn:Tail;injection Run as -> <-.
destruct(IHp Found _ _ Tail)as(u & last & Path & End & M & T).
exists u,last;split;[eapply after_dec;eassumption|auto].
- rewrite fix_clock_evaluate in Run;destruct(evaluate(p1,st0))as[[r|]z]eqn:A;[discriminate Run|].
destruct(IHp2 Found _ _ Run)as(u & last & Path & End & M & T).
exists u,last;split;[eapply after_seq;eassumption|auto].
- destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc [ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock st0=?0)eqn:C;[discriminate Run|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in Run;destruct(evaluate(pc,_))as[[r|]mid]eqn:R;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Sh;[|discriminate Run];apply Bool.andb_true_iff in Sh as[X Y];apply bool_decide_spec in X,Y.
match type of Run with context[evaluate(before_mark late p,?st)]=>destruct(evaluate(before_mark late p,st))as[o z]eqn:Tail end.
injection Run as -> <-;destruct(IHp Found _ _ Tail)as(u & last & Path & End & M & T).
exists u,last;split;[eapply after_bind;[exact Here|exists vs;auto|exact R|exact X|exact Y|exact Path]|auto].
all: repeat split;assumption.
Qed.
End Qz1dd4.

Module Qz1dd5.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz62f Qz60f Qz162 ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz2f5 Qz99b Qz192 Qz1a2 Qzfd7 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Definition admission_body:=function_body guestFn_check_transaction.
Definition admission_origin(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "price" /\f=strlit "check_transaction")|_=>false end.
Example admission_after_record:
forallb(cut_entry alloc_output_mark admission_origin before_block_output)(functions guestAst)=true /\
before_cut alloc_output_mark admission_origin before_block_output Qz1d.entry_call=true /\
before_cut alloc_output_mark admission_origin before_block_output admission_binding=false /\
forallb(excluded_entry admission_origin Qz5da.writer_family)(functions guestAst)=true /\
excludes_site admission_origin Qz5da.writer_family allocate_output=true /\
forallb(excluded_entry admission_origin clear_family)(functions guestAst)=true /\excludes_site admission_origin clear_family clear_output=true /\
admission_origin output_init=false /\admission_origin(Seq clear_output output_tail)=false /\admission_origin admission_binding=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1dd5.

Module Qz1dd6.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz62f Qz60f Qz162 ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz2f5 Qz99b Qz192 Qz1a2 Qzfd7 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz1dd5 Qz16a0 Qz954 Qz659 Qz9de Qz3ff Qz5f7 Qz634 Qz16c8 Qz46.
Import Qzfdb Qz46a Qz6c0 Qz10a3 Qz46b Qz320 Qza4 Qz19d Qzcb0 Qz6ca Qz17fd Qz516 Qz180a.
Definition price_callees f:=existsb(fun k=>bool_decide(f=strlit k))["_rlp_validate_items_body";"acct_empty";"acct_new";"alloc";"calculate_blob_gas_price";"calculate_total_blob_gas";"check_transaction";"decode_account_from_leaf";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"fee_mul";"get_account";"get_account_optional";"get_code";"get_pre_state_account_optional";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"is_valid_delegation";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"min";"mpt_fail";"mul64x64";"nlz32";"nodedb_lookup";"record_pre_state_read";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"sk_make";"taylor_exponential";"trap_with";"trie_lookup";"trie_walk";"u256_add";"u256_add_carry";"u256_div";"u256_divmod";"u256_fits_word";"u256_from_word";"u256_is_zero";"u256_lt";"u256_mul";"u256_mul_full";"u256_sub";"u256_to_digits";"udivmod";"ws_account_leaf";"ws_get_account_optional";"ws_get_code"].
End Qz1dd6.

Module Qz1dd7.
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
Import Qz7e Qz1d Qz5 Qz3 Qz19d Qz248 Qz3c Qz1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1a3 Qz2ff Qz17 Qz4da Qz1801 Qz19c Qz51.
Definition validated_tail:=match after_sender_recovery with Seq _ (DecCall _ _ _ _ q)=>q|_=>Skip end.
End Qz1dd7.

Module Qz1dd8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import Qz5 Qz3 Qz7e Qz2b8 Qz2b7 Qz39b Qz2f4 Qz4c1 Qz5ed Qz19d Qz5f7 Qz9dc Qz659 Qz6b8.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz654 Qz320 Qz972 Qz973 Qz31f Qz1.
Import Qz9de Qz652 Qz655 Qz638 Qz954 Qz162 Qz4b Qz17 Qz2ff Qz46.
Import Qz1dd5 Qz1dd6 Qzd0f.
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition admission_field f:=f=transaction_reads \/ f=block_reads \/ f=transaction_code.
End Qz1dd8.

Module Qz1dd9.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz62f Qz60f Qz162 ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz2f5 Qz99b Qz192 Qz1a2 Qzfd7 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz248 Qz4da.
Definition post_price_blob:=match after_check with Seq _ q=>q|_=>Skip end.
Definition post_price_account:=match post_price_blob with DecCall _ _ _ _ q=>q|_=>Skip end.




Import Qz7f Qz191 Qz516.
End Qz1dd9.

Module Qz1dda.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz60f ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz2f5 Qz99b Qz192 Qz1a2 Qzfd7 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz1dd5 Qz16a0 Qz954 Qz9de Qz5f7 Qz634 Qz16c8.
Import Qzfdb Qz46a Qz6c0 Qz10a3 Qz46b Qz320 Qza4 Qz19d Qzcb0 Qz6ca Qz17fd Qz516 Qz180a.
Import Qz10a2 Qzfda Qz6a2 Qz3fc Qz3fa Qz39b Qz10f1 Qz16d2 Qz3ff.
Import Qz975 Qzd13 Qzfd8 Qz10b5 Qz10a1 Qz63b Qz6c5 Qz5f Qz2f0 Qz97e Qz977 Qzd10 Qz62f Qz46.
Import Qz1dd6 Qz1dd7 Qzd0f Qz973 Qz972 Qz654 Qz19b Qz659 Qz162 Qz1dd8 Qz248 Qz4da.
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition admission_read_frames {F}(en:state 64 F)bo off:=forall u field holder tab key t rv,
reached admission_body en setter u ->admission_field field ->field_table_entry u field holder tab key ->
evaluate(setter,u)=(Some(panSem.Return rv),t) ->memory t(bo+n2w off)%w=memory u(bo+n2w off)%w.
End Qz1dda.

Module Qz1ddb.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz60f ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz2f5 Qz99b Qz192 Qz1a2 Qzfd7 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz1dd5 Qz16a0 Qz954 Qz9de Qz5f7 Qz634 Qz16c8.
Import Qzfdb Qz46a Qz6c0 Qz10a3 Qz46b Qz320 Qza4 Qz19d Qzcb0 Qz6ca Qz17fd Qz516 Qz180a.
Import Qz10a2 Qzfda Qz6a2 Qz3fc Qz3fa Qz39b Qz10f1 Qz16d2 Qz3ff.
Import Qz975 Qzd13 Qzfd8 Qz10b5 Qz10a1 Qz63b Qz6c5 Qz5f Qz2f0 Qz97e Qz977 Qzd10 Qz62f Qz46.
Import Qz1dd6 Qz1dd7 Qzd0f Qz972 Qz654 Qz19b Qz659 Qz162 Qz248 Qz4da.
Import Qz1dd9 Qz19e Qz973 Qz1dd8.
Import Qz1dda Qzbe8.
Local Abbreviation lookup := (function_body guestFn_get_account).
Local Abbreviation setter := (function_body guestFn_htab_set).
Definition after_price_account:=match post_price_account with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition lookup_table_frames {F}(en:state 64 F)bo off:=forall u field holder tab key t v,reached lookup en setter u ->
admission_field field ->field_table_entry u field holder tab key ->evaluate(setter,u)=(Some(panSem.Return v),t) ->
memory t(bo+n2w off)%w=memory u(bo+n2w off)%w.
End Qz1ddb.

Module Qz1ddc.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz62f Qz60f Qz162 ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz2f5 Qz99b Qz192 Qz1a2 Qzfd7 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz248 Qz4da.
Import Qz750 Qz74f Qz74a Qz46 Qz1855 Qz3c Qz1dd4 Qz17dc Qzd87 Qz2f9 Qz159.
Import Qz2c8 Qz74b.
Import Qz2f0 Qz97e Qz1861 Qz17ec Qz1dd6 Qz1ddb Qz195 Qz400 Qz2ff.
Lemma normally_returned_binding {F} k sh f args tail (s t:state 64 F):
evaluate(DecCall k sh f args tail,s)=(None,t) ->
exists body ls rt v z last,Qz7e.entry_call s f args body ls rt /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let ready:=set_var k v(set_locals(locals s)z)in
child_run(DecCall k sh f args tail)s tail ready /\evaluate(tail,ready)=(None,last) /\t=leave_local s last k.
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L;[|discriminate];destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply andb_true_iff in Sh as[X Y];apply bool_decide_spec in X,Y.
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
assert(Ent:Qz7e.entry_call s f args b ls rt)by(exists vs;auto).
do 6 eexists;split;[exact Ent|split;[exact R|split;[eapply continuation_run;eassumption|split;[exact E|reflexivity]]]].
Qed.
End Qz1ddc.

Module Qz1ddd.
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
Import Qz1d Qz7e Qz2f4 Qz431 Qz17 Qz5e2 Qz436 Qz435 Qz400 Qz43a Qz434 Qz432 Qz16cd Qz1012 Qz16ce Qz4be Qz4bf Qz1 Qz5 Qz3 Qz63 Qz4b Qz2f9 Qz8c Qz2ff.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz7 Qz5ea Qz5eb Qz891 Qz29d Qzfdc Qz40a Qz78e Qz31f Qz316 Qz22 Qz437 Qz19d Qz1a3 Qz51 Qz3a5 Qz31c.
Import Qz10b9 Qz16cf Qz62f Qz60f Qz162 ProtectedGlobal.
Import Qzfdd Qz6b7 Qz9e3 Qz17e Qz2f5 Qz99b Qz192 Qz1a2 Qzfd7 Qz5dc Qz5da Qz5db Qz5d9 Qz5f9.
Import Qz248 Qz4da.
Import Qz750 Qz74f Qz74a Qz46 Qz1855 Qz3c Qz1dd4 Qz17dc Qzd87 Qz2f9 Qz159.
Import Qz2c8 Qz74b.
Import Qz2f0 Qz97e Qz1861 Qz1dd6 Qz1ddb Qz195 Qz400 Qz2ff.
Import Qz1ddc Qz17ec Qz17eb Qzdc5 Qz17ea Qz19a Qz511 Qz744 Qz3e Qz516.
Lemma normal_choice_child {F} g x y(s t:state 64 F):
evaluate(If g x y,s)=(None,t) ->
(child_run(If g x y)s x s /\evaluate(x,s)=(None,t)) \/ (child_run(If g x y)s y s /\evaluate(y,s)=(None,t)).
Proof.
rewrite evaluate_eqn;cbn [evaluate_body];destruct(eval s g)as[[[w]| | ]|]eqn:E;try discriminate.
pose proof(branch_run g x y s w E)as Edge;destruct(negb _)in Edge|-*;auto.
Qed.
End Qz1ddd.

Module Qz1dde.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz159 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Ast.
Import Qz67 Qz18d Qz65 Qz17 Qzd7 Qz131 Qz49.
Import Qz1dd2.
Import Qz1dd3 Qz3b5 Qz39a Qz248 Qz2c8 Qz1ddd Qz195 Qz2a0 Qz19b Qz1c8.
Definition read_recipient_arm (fixed:bool):prog 64:=if fixed then width_call(strlit "tx_fixed_bytes")[loc "arr";loc "k";panLang.Const(n2w 20)]
else width_call(strlit "tx_to_item")[loc "arr";loc "k"].
Definition write_recipient:=panLang.Store(increment(strlit "tx")(n2w 152))(loc "w"):prog 64.
Definition recipient_mark (p:prog 64):=match p with Seq(If _ (panLang.Call _ f _) (panLang.Call _ g _)) _=>bool_decide(f=strlit "tx_fixed_bytes") &&bool_decide(g=strlit "tx_to_item")|_=>false end.
Definition recipient_guard:=match prefix_target recipient_mark [] rlp_decoder with Some(Seq(If g _ _) _)=>g|_=>panLang.Const(n2w 0)end.
Definition decode_recipient_choice:=If recipient_guard (read_recipient_arm true)(read_recipient_arm false).
Definition recipient_suffix:=match prefix_target recipient_mark [] rlp_decoder with Some(Seq _ (Seq _ q))=>q|_=>panLang.Skip end.


Local Opaque evaluate guest_table guestAst recipient_suffix.
Lemma to_item_lookup:FLOOKUP guest_table(strlit "tx_to_item")=Some([(strlit "arr",One);(strlit "i",One)],(function_body guestFn_tx_to_item,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma decoded_recipient_call {F}(s t:state 64 F) (fixed:bool) tx arr j count lo hi (tab:word 64):
mapped s ->has_word s(strlit "tx")tx ->has_word s(strlit "arr")arr ->has_word s(strlit "k")(n2w j) ->
bounded_descriptors s arr count lo hi ->j<count ->hi+7<=w2n tab ->evaluate(read_recipient_arm fixed,s)=(None,t) ->
has_word t(strlit "tx")tx /\exists key,has_word t(strlit "w")key /\(key=n2w 0 \/lo<=w2n key /\w2n key+27<=w2n tab).
Proof.
intros M Tx A K Rows J End;destruct fixed;intro Run;
destruct(width_call_result _ _ _ _ Run)as(vs & pc & ls & sh & val & z & Args & L & Body & ->);
cbn[extra.OPT_MMAP eval loc]in Args;rewrite A,K in Args;injection Args as <-.
all: split;[apply bind_other;[discriminate|exact Tx]|].
- unfold lookup_code in L;rewrite(proj1 M),fixed_bytes_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(decoded_recipient_range en z arr count lo hi j tab val _ M ltac:(reflexivity) ltac:(reflexivity) Rows J End (or_intror(conj eq_refl eq_refl)) Body)as(key & -> & Range).
exists key;exact(conj(bind_same _ _ _)Range).
- unfold lookup_code in L.
rewrite(proj1 M),to_item_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(decoded_recipient_range en z arr count lo hi j tab val _ M ltac:(reflexivity) ltac:(reflexivity) Rows J End (or_introl eq_refl) Body)as(key & -> & Range).
exists key;exact(conj(bind_same _ _ _)Range).
Qed.
End Qz1dde.

Module Qz1ddf.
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

Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz39b Qz3a1.
Import Qzc89 Qz399.
Import Qz10d1 Qzc8c Qz3e.
Import Qz10d2.
Lemma access_header_cell {F} (s t:state 64 F) tx hp fp sp:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->evaluate(access_binding,s)=(None,t) ->
forall a,w2n a+8<=w2n tx+208 ->memory t a=memory s a.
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
change(memory last a=memory s a);rewrite(Clean a);try (intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia).
apply(Frame (word_points_to a(memory s a)));[intros b ->;lia|reflexivity].
Qed.
Theorem optional_access_header_cell {F}(s t:state 64 F) tx hp fp sp a:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s(strlit "tx")tx ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->evaluate(optional_access,s)=(None,t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;unfold optional_access in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]eqn:Cond in E;try discriminate E.
destruct(negb(bool_decide(test=n2w 0)))eqn:Take in E.
2:{ rewrite evaluate_eqn in E;injection E as <-;exists hp;auto 8 using N.le_refl. }
destruct(normal_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & ret & mid & last & _ & L & Call & Body & ->).
rewrite(proj1 M)in L.
assert(Pre:Qz97.framed (set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)
by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(list_item_frame _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_ & _ & Pm & (_ & _ & Below) & _).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Tb:has_word bound(strlit "tx")tx)by(unfold bound,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
pose proof(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Call M)as Mb.
destruct(access_binding_table bound last _ _ _ _ Mb Pm O Tb Fit Body)
as(p & n & ws & _ & _ & _ & _ & _ & next & Ptr & Ord & Grow & _).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|]]].
change(memory last a=memory s a);rewrite(access_header_cell bound last _ _ _ _ Mb Pm O Tb Fit Body a Low).
apply Below;destruct O as(_ & H & H' & _);lia.
Qed.
Lemma blob_or_auth_header_cell {F}(s t:state 64 F) auth tx a hp fp sp:
mapped s ->has_word s(strlit "tx")tx ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->
evaluate((if auth:bool then tagged_arm else blob_arm),s)=(None,t) ->
exists next,arena_pointers t next fp sp /\ordered_arenas next fp sp /\w2n hp<=w2n next /\memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run.
assert(Away:forall i,208<=i<400 ->a<>(tx+n2w i)%w)by(intros i R Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia).
destruct auth.
- destruct(word_tag_or_skip s t (strlit "t")(n2w 4)list_arm Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(authorizations_preserve_cell s t a tx M Tx Tag (Away 272 ltac:(lia))(Away 280 ltac:(lia)) Run hp fp sp P O ltac:(lia)).
- destruct(word_tag_or_skip s t (strlit "t")(n2w 3)(match blob_arm with If _ body _=>body|_=>Skip end) Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(blob_arm_preserves s t a tx M Tx Tag ltac:(intros;apply Away;lia) Run hp fp sp P O ltac:(lia)).
Qed.
Theorem decoder_suffix_header_cell {F}(s t:state 64 F) tx hp fp sp a rv:
mapped s ->has_word s(strlit "tx")tx ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->
evaluate(Seq optional_access after_access,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run;destruct(returning_sequence optional_access after_access s t rv eq_refl Run)as(u & Acc & Rest).
destruct(optional_access_header_cell s u tx hp fp sp a M P O Tx Fit Low Acc)as(h1 & P1 & O1 & G1 & E1).
assert(Tu:has_word u(strlit "tx")tx)by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") optional_access eq_refl _ _ _ Acc Logic.I);exact Tx).
pose proof(mapped_preserved _ s u _ Acc M)as Mu.
rewrite following_access in Rest;destruct(returning_sequence blob_arm (Seq tagged_arm signature_fields) u t rv eq_refl Rest)as(v & Blob & R2).
destruct(blob_or_auth_header_cell u v false tx a h1 fp sp Mu Tu P1 O1 ltac:(lia) Low Blob)as(h2 & P2 & O2 & G2 & E2).
assert(Tv:has_word v(strlit "tx")tx)by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") blob_arm eq_refl _ _ _ Blob Logic.I);exact Tu).
pose proof(mapped_preserved _ u v _ Blob Mu)as Mv.
destruct(returning_sequence tagged_arm signature_fields v t rv eq_refl R2)as(z & Auth & Sign).
destruct(blob_or_auth_header_cell v z true tx a h2 fp sp Mv Tv P2 O2 ltac:(lia) Low Auth)as(h3 & P3 & O3 & G3 & E3).
assert(Tz:has_word z(strlit "tx")tx)by(unfold has_word;rewrite(Qz3e.framed_sound (strlit "tx") tagged_arm eq_refl _ _ _ Auth Logic.I);exact Tv).
pose proof(signature_record_outside z t tx rv a ltac:(intros d R Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia) (eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mv)) Tz Sign)as(_ & E4).
now rewrite E4,E3,E2,E1.
Qed.
End Qz1ddf.

Module Qz1de0.
Import Qz2b7.
Import Qz2ff.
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
Import Qzc8f Qz1dde Qz1ddf Qz10d2 Qz321 Qz4be Qz4bf Qz17dc.
Import Qz18c2 Qz1242 Qz1240 Qz39e.
Section Region.
Variable floor:N.
Hypothesis bound:floor<=400.
Definition region_cells_frame {F}(se:senv)(p:prog 64):=forall(s t:state 64 F) tx hp fp sp,
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s tx_key tx ->
sok se s ->w2n tx+400<=w2n hp ->evaluate(p,s)=(None,t) ->arena_pointers t hp fp sp /\
forall a,w2n tx+floor<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Local Lemma prefix_read se {F} p:read_only no_reads p=true ->@region_cells_frame F se p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(read_only_sound _ (@no_reads_sound F) _ Q _ _ _ (proj1 M) E) as Same.
unfold arena_pointers;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Local Lemma prefix_store se {F} off e n:vsize se e=Some n ->off+8*n<=floor ->@region_cells_frame F se (Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Size Room s t tx hp fp sp M P O T So Lim E;split;[unfold arena_pointers;rewrite(proj2(store_keeps_bindings _ _ _ _ E));exact P|].
intros a After Before;change(evaluate(Store(increment tx_key(n2w off))e,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn [evaluate_body]in E;rewrite(increment_eval _ _ _ _ T)in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];cbn [ValWord]in E.
destruct(mem_stores (tx+n2w off)%w (flatten v)(memaddrs s)(memory s))as[m|]eqn:Write;[injection E as <-|discriminate].
eapply misses_words_sound;[apply outside_words_miss|exact Write].
intros d D Eq;apply(f_equal w2n)in Eq;rewrite(vsize_sound se s e v n So V Size)in D;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Lemma prefix_pair_field se {F} off key i:sget se key=Some(Comb[One;One]) ->
(i=0 \/i=1) ->off+8<=floor ->
@region_cells_frame F se(Store(increment tx_key(n2w off))(RField i(Var Local key))).
Proof.
intros Name I Off s t tx hp fp sp M P O T S Room E.
destruct(S _ _ Name)as(val & V & Sh);destruct(Qz196.shaped_pair val Sh)as(x & y & ->).
assert(Read:exists w,eval s(RField i(Var Local key))=Some(ValWord w)).
{ destruct I as[->| ->];cbn[eval];rewrite V;[exists x|exists y];reflexivity. }
destruct Read as(w & W);destruct(stored_word s t _ _ _ _ (increment_eval _ _ _ _ T) W E)as(_ & _ & Keep).
split;[unfold arena_pointers;rewrite(proj2(store_keeps_bindings _ _ _ _ E));exact P|].
intros cell Lo Hi;apply Keep;intro Eq;subst cell;rewrite frame_slot_offset in Lo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Lemma prefix_seq se {F} p q:Qz3e.framed tx_key p=true ->
@region_cells_frame F se p ->@region_cells_frame F se q ->@region_cells_frame F se (Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(seq_done _ _ _ _ E) as (u & Part & End).
destruct(L _ _ _ _ _ _ M P O T A Room Part) as (Pu & Cu).
assert(Tu:has_word u tx_key tx) by (unfold has_word;rewrite(framed_sound _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _ (mapped_preserved _ _ _ _ Part M) Pu O Tu (sok_SP se s u A (run_keeps_shapes(p,s)None u Part(or_introl eq_refl))) Room End) as (Pt & Ct).
split;[exact Pt|intros a Low High;rewrite(Ct a Low High);apply Cu;assumption].
Qed.
Local Lemma prefix_decl se {F} key sh e p:key<>tx_key ->@region_cells_frame F ((key,sh)::se) p ->@region_cells_frame F se(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;pose proof E as Raw;destruct(normal_decl _ _ _ _ _ _ E)as(v & u & V & Run & ->).
assert(Sh:shape_of v=sh)by(rewrite evaluate_eqn in Raw;cbn [evaluate_body]in Raw;rewrite V in Raw;destruct(bool_decide _)eqn:B in Raw;[apply bool_decide_spec in B;congruence|discriminate]).
apply(IH (set_var key v s) u tx hp fp sp M P O);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T|exact(sok_cons _ _ _ _ _ A Sh)|exact Room|exact Run].
Qed.
Local Lemma prefix_if se {F} e p q:@region_cells_frame F se p ->@region_cells_frame F se q ->@region_cells_frame F se(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Local Lemma prefix_framed_call se {F} key f args:@frame_call F f ->
@region_cells_frame F se(Call(Some(Some(Local,key),None)) f args).
Proof.
intros Pure s t tx hp fp sp M P O T A Room E;destruct(assignment_call _ _ _ _ _ E) as (vs & pc & ls & sh & val & mid & _ & L & Run & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:Qz97.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run) as (_ & _ & Q & (_ & _ & Below) & _).
split;[exact Q|intros a Low High;apply Below;destruct O as (_ & H & H' & _);lia].
Qed.

Local Lemma prefix_bind se {F} key shape f args q:key<>tx_key ->@frame_call F f ->
@region_cells_frame F ((key,shape)::se) q ->@region_cells_frame F se(DecCall key shape f args q).
Proof.
intros Ne Callee IH s t tx hp fp sp M P O T S Room E.
destruct(shaped_bind _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & mid & last & _ & L & Call & Sh & Body & ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in *.
assert(Pre:Qz97.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm & _ & Q & (_ & _ & Below) & _).
set(z:=set_var key val(set_locals(locals s)mid))in *.
assert(Tz:has_word z tx_key tx)by(unfold z,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T).
assert(Sz:sok ((key,shape)::se) z)by(unfold z;apply sok_cons;[exact S|exact Sh]).
destruct(IH z last tx hp fp sp Mm Q O Tz Sz Room Body)as(Pt & Keep).
split;[exact Pt|intros a Lo Hi;change(memory last a=memory s a);rewrite(Keep a Lo Hi);apply Below;destruct O as(_ & H & H' & _);lia].
Qed.
End Region.
Definition slice_cells_frame {F}:=@region_cells_frame 400 F.

Theorem checked_descriptor_cells {F}:@slice_cells_frame F [] (before_mark recipient_mark after_slices).
Proof.
unfold slice_cells_frame;cbv [after_slices slices_binding after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name recipient_mark rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;discriminate]|
apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|
apply prefix_framed_call;first[match goal with |-(_<=_)%N=>lia end|exact(@scalar_word_frame F)|exact(@scalar_value_frame F)]].
Qed.
Theorem checked_access_header_cells {F}:@region_cells_frame 208 F [] (before_mark mark_access after_slices).
Proof.
cbv [after_slices slices_binding after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name mark_access rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;congruence]|
apply prefix_pair_field;[lia|reflexivity|solve[left;reflexivity|right;reflexivity]|lia]|
apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|
apply prefix_framed_call;[lia|first[exact(@scalar_word_frame F)|exact(@scalar_value_frame F)|exact(@fixed_item_frame F)|exact(@to_item_frame F)]]|
apply prefix_bind;[lia|discriminate|exact(@bytes_item_frame F)|]].
Qed.

Definition after_source_extent:=match after_tx_alloc with Seq _ (Seq _ (Seq _ q))=>q|_=>Skip end.
Theorem checked_envelope_header_cells {F}:@region_cells_frame 208 F [] (before_mark(binding_name "lst")after_source_extent).
Proof.
cbv [after_source_extent after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;congruence]|
apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|
apply prefix_framed_call;first[match goal with |-(_<=_)%N=>lia end|exact(@full_framed F)]].
Qed.

Import Qz65.
Theorem read_prefix_descriptors {F}(s t:state 64 F) tx arr n hp fp sp lo hi:
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->has_word s tx_key tx ->
w2n tx+400<=w2n arr ->w2n arr+n*16<=w2n hp ->bounded_descriptors s arr n lo hi ->
caller_path recipient_mark (Seq decode_recipient_choice(Seq write_recipient recipient_suffix)) t after_slices s ->
bounded_descriptors t arr n lo hi.
Proof.
intros M P O Tx Base End Rows Path;destruct(before_mark_state _ _ _ _ _ Path)as(z & Run & Same).
destruct(checked_descriptor_cells s z tx hp fp sp M P O Tx ltac:(intros x sh Bad;discriminate) ltac:(lia) Run)as(_ & Keep).
assert(Word:forall j k,j<n ->k=0 \/ k=8 ->memory t(arr+n2w(j*16+k))%w=memory s(arr+n2w(j*16+k))%w).
{ intros j k J K;rewrite <-(f_equal(fun d=>fst d(arr+n2w(j*16+k))%w)Same:memory z(arr+n2w(j*16+k))%w=memory t(arr+n2w(j*16+k))%w).
apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
intros j J;destruct(Rows j J)as(p & l & (Pointer & Size) & Bounds);exists p,l;split;[|exact Bounds].
unfold descriptor;rewrite(proj2(descriptor_offset arr j 8)),(proj1(descriptor_offset arr j 8)).
rewrite(Word j 8 J(or_intror eq_refl));replace(j*16)with(j*16+0)by lia;rewrite(Word j 0 J(or_introl eq_refl)),N.add_0_r.
rewrite <-(proj1(descriptor_offset arr j 8)),<-(proj2(descriptor_offset arr j 8));auto.
Qed.
End Qz1de0.

Module Qz1de1.
Import Qz2ff.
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
Import Qzc8f Qz1dde Qz1ddf Qz10d2 Qz321 Qz4be Qz4bf Qz17dc.
Definition record_prefix_frame (lo:N) {F} (pr:prog 64):=forall(s t:state 64 F) tx hp fp sp,
mapped s ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
has_word s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->
evaluate(pr,s)=(None,t) ->arena_pointers t hp fp sp /\
forall a,w2n a+8<=w2n tx+lo ->memory t a=memory s a.
Local Lemma prefix_read (lo:N) {F} p:read_only no_reads p=true ->@record_prefix_frame lo F p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(read_only_sound _ (@no_reads_sound F) _ Q _ _ _ (proj1 M) E) as Same.
unfold arena_pointers;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Local Lemma prefix_store (lo:N) {F} off e:lo<=off<400 ->
@record_prefix_frame lo F (Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Off s t tx hp fp sp M P O T A Room E;split;[unfold arena_pointers;rewrite(proj2(store_keeps_bindings _ _ _ _ E));exact P|].
intros a Low;eapply(store_above s t _ _ (tx+n2w off)%w (w2n tx+lo) M (increment_eval _ _ _ _ T));[rewrite frame_slot_offset by (pose proof(w2n_lt hp);lia);lia|exact E|lia].
Qed.
Local Lemma prefix_seq (lo:N) {F} p q:Qz3e.framed tx_key p=true ->
@record_prefix_frame lo F p ->@record_prefix_frame lo F q ->@record_prefix_frame lo F (Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(seq_done _ _ _ _ E) as (u & Part & End).
destruct(L _ _ _ _ _ _ M P O T A Room Part) as (Pu & Cu).
assert(Tu:has_word u tx_key tx) by (unfold has_word;rewrite(framed_sound _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _ (mapped_preserved _ _ _ _ Part M) Pu O Tu A Room End) as (Pt & Ct).
split;[exact Pt|intros a Low;rewrite(Ct a Low);apply Cu;exact Low].
Qed.
Local Lemma prefix_decl (lo:N) {F} key sh e p:key<>tx_key ->@record_prefix_frame lo F p ->@record_prefix_frame lo F(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;destruct(normal_decl _ _ _ _ _ _ E) as (v & u & _ & Run & ->).
apply(IH (set_var key v s) u tx hp fp sp M P O);[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T|exact A|exact Room|exact Run].
Qed.
Local Lemma prefix_if (lo:N) {F} e p q:@record_prefix_frame lo F p ->@record_prefix_frame lo F q ->@record_prefix_frame lo F(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e) as [[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Local Lemma prefix_framed_call (lo:N) {F} key f args:lo<=400 ->@frame_call F f ->
@record_prefix_frame lo F(Call(Some(Some(Local,key),None)) f args).
Proof.
intros Small Pure s t tx hp fp sp M P O T A Room E;destruct(assignment_call _ _ _ _ _ E) as (vs & pc & ls & sh & val & mid & _ & L & Run & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:Qz97.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run) as (_ & _ & Q & (_ & _ & Below) & _).
split;[exact Q|intros a Low;apply Below;destruct O as (_ & H & H' & _);lia].
Qed.

Local Lemma prefix_bind (lo:N) {F} key shape f args q:lo<=400 ->key<>tx_key ->@frame_call F f ->@record_prefix_frame lo F q ->
@record_prefix_frame lo F(DecCall key shape f args q).
Proof.
intros Small Ne Callee IH s t tx hp fp sp M P O T A Room E.
destruct(normal_bind _ _ _ _ _ _ _ E) as (vs & pc & ls & rt & val & mid & last & _ & L & Call & Body & ->);rewrite(proj1 M) in L.
set(entry:=set_locals ls(dec_clock s)) in *.
assert(Pre:Qz97.framed entry entry hp fp sp) by (split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call) as (Mm & _ & Q & (_ & _ & Below) & _).
set(bound:=set_var key val(set_locals(locals s)mid)) in *.
assert(Tb:has_word bound tx_key tx) by (unfold bound,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence ||exact T).
destruct(IH bound last tx hp fp sp Mm Q O Tb A Room Body) as (Pt & Clean).
split;[exact Pt|intros a Low;change(memory last a=memory s a);rewrite(Clean a Low);apply Below;destruct O as (_ & H & H' & _);lia].
Qed.
Local Example recipient_to_access:
prefix_target mark_access [strlit "tx"] recipient_suffix=Some(Seq optional_access after_access).
Proof. reflexivity. Qed.
Theorem checked_recipient_tail {F}:@record_prefix_frame 160 F (before_mark mark_access recipient_suffix).
Proof.
cbv [recipient_suffix recipient_mark prefix_target rlp_decoder function_body guestFn_decode_transaction_rlp body before_mark mark_access].
repeat first [apply prefix_read;reflexivity|apply prefix_store;split;vm_compute;discriminate || reflexivity|
apply prefix_seq;[reflexivity| |]|apply prefix_decl;[discriminate|]|apply prefix_framed_call;[lia|exact(@scalar_value_frame F)]|
apply prefix_bind;[lia|discriminate|exact(@bytes_item_frame F)|]].
Qed.

Theorem recipient_tail_preserves_record {F}(s t:state 64 F) tx hp fp sp ret:
mapped s ->has_word s(strlit "tx")tx ->aligned 3 tx ->arena_pointers s hp fp sp ->ordered_arenas hp fp sp ->
w2n tx+400<=w2n hp ->evaluate(recipient_suffix,s)=(Some(panSem.Return ret),t) ->
forall cell,w2n cell+8<=w2n tx+160 ->memory t cell=memory s cell.
Proof.
intros M Tx Al P O Fit Run.
destruct(checked_prefix_path _ _ _ _ recipient_to_access _ _ _ _ _ (reached_root _ s) Run)as(u & fin & Path & Site & Names & Rest).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ Rest)as(exit & Exit & Same).
rewrite Run in Exit;injection Exit as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(z & Prefix & End).
destruct(checked_recipient_tail s z tx hp fp sp M P O Tx Al Fit Prefix)as(Pz & Keep).
assert(Gu:globals z=globals u)by exact(f_equal snd End).
assert(Pu:arena_pointers u hp fp sp)by(unfold arena_pointers;rewrite <-Gu;exact Pz).
assert(Tu:has_word u(strlit "tx")tx)by(unfold has_word;rewrite Names by(left;reflexivity);exact Tx).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
intros cell Low;pose proof(decoder_suffix_header_cell u fin tx hp fp sp cell ret Mu Tu Pu O Fit ltac:(lia) Rest)as Tail.
rewrite(f_equal(fun d=>fst d cell)Same:memory t cell=memory fin cell),Tail,<-(f_equal(fun d=>fst d cell)End:memory z cell=memory u cell);exact(Keep cell Low).
Qed.
End Qz1de1.

Module Qz1de2.
Import Qz5f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz3 Qz7f Qz3d Qz29f Qzdb Qz346 Qz4c Qz3e Qz5d3 Qz5d4 Qz5df Qz1a3 Qz5 Qz4ba Qz8c Qz7e Qz1.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz73b Qz46 Qz163 Qz64 Qz4d Qz63 Qz36.
Import Qz73c Qz3c Qz1b Qz60 Qz58 Qz159 Qz191 Qz31 Qz465 Qz1a2 Qz194.
Import panProps.
Import Ast.
Import Qz67 Qz18d Qz65 Qz17 Qzd7 Qz131 Qz49.
Import Qz1dd2.
Import Qz1dd3 Qz3b5 Qz39a Qz248 Qz2c8 Qz1ddd Qz195 Qz2a0 Qz19b Qz1c8.
Import Qz1dde Qz1de1 Qzc8f Qz399 Qz2ff Qz321 Qz4b8 Qz3a5 Qz39b Qz1b0.
Import alignment.
Local Opaque evaluate guest_table guestAst recipient_suffix.
Local Lemma recipient_choice_frame {F}:@tx_region_step F decode_recipient_choice.
Proof. unfold decode_recipient_choice;apply region_if;unfold read_recipient_arm,width_call;apply region_framed_call;[apply fixed_item_frame|apply to_item_frame]. Qed.
Local Example returns_tx:returns_local(strlit "tx")recipient_suffix=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recipient_choice_returns {F}(b fin:state 64 F) ret tx arr j count lo hi (tab hp fp sp:word 64):
mapped b ->evaluate(Seq decode_recipient_choice(Seq write_recipient recipient_suffix),b)=(Some(panSem.Return ret),fin) ->
has_word b(strlit "tx")tx ->has_word b(strlit "arr")arr ->has_word b(strlit "k")(n2w j) ->
bounded_descriptors b arr count lo hi ->j<count ->hi+7<=w2n tab ->aligned 3 tx ->
arena_pointers b hp fp sp ->ordered_arenas hp fp sp ->w2n tx+400<=w2n hp ->
exists key,ret=ValWord tx /\gas_cell fin tx 152=panSem.Word key /\(key=n2w 0 \/lo<=w2n key /\w2n key+27<=w2n tab).
Proof.
intros Mb Exec Tx A K Rows J End Al P O Fit.
destruct(returning_sequence decode_recipient_choice _ b fin ret eq_refl Exec)as(c & Read & Rest).
destruct(returning_sequence write_recipient _ c fin ret eq_refl Rest)as(after & Put & Tail).
destruct(recipient_choice_frame b c tx hp fp sp Mb P O Tx Al Fit Read)as(Pc & _).
assert(Q:has_word c(strlit "tx")tx /\exists key,has_word c(strlit "w")key /\(key=n2w 0 \/lo<=w2n key /\w2n key+27<=w2n tab)).
{ destruct(normal_choice_child _ _ _ _ _ Read)as[(_ & E)|(_ & E)];[exact(decoded_recipient_call b c true tx arr j count lo hi tab Mb Tx A K Rows J End E)|exact(decoded_recipient_call b c false tx arr j count lo hi tab Mb Tx A K Rows J End E)]. }
destruct Q as(T & key & W & Bounds).
destruct(stored_word c after _ (loc "w") _ key (increment_eval c _ tx (n2w 152) T) W Put)as(_ & Cell & _).
destruct(store_keeps_bindings _ _ _ _ Put)as(L & G).
assert(Ta:has_word after(strlit "tx")tx)by(unfold has_word;rewrite L;exact T).
assert(Pa:arena_pointers after hp fp sp)by(unfold arena_pointers;rewrite G;exact Pc).
exists key;split;[eapply(returns_local_sound _ _ returns_tx);[exact Ta|exact Tail]|split;[|exact Bounds]].
unfold gas_cell;exact(eq_trans(recipient_tail_preserves_record after fin tx hp fp sp ret (mapped_preserved _ _ _ _ Put (mapped_preserved _ _ _ _ Read Mb))
Ta Al Pa O Fit Tail (tx+n2w 152)%w ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia))Cell).
Qed.
End Qz1de2.

Module Qz1de3.
Import Qz159.
Import Qz4da.
Import alignment.
Import Qzd87 Qz4bf Qz4be.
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
Import Qza5 Qza6 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1dde Qz1de2 Qz1dd3 Qz65.
Import Qz60 Qz3e Qz1ddd Qz46.
Definition slot_interval {F}(s:state 64 F) key (bounds:option(N*N)):=match bounds with
|None=>True|Some(lo,hi)=>exists w,has_word s key w /\lo<=w2n w<=hi end.
Definition interval_step key pre (p:prog 64) post:=forall F(s t:state 64 F),slot_interval s key pre ->
evaluate(p,s)=(None,t) ->slot_interval t key post.
Definition join_intervals (x y:option(N*N)):=match x,y with
|Some(l,h),Some(l',h')=>Some(N.min l l',N.max h h')|_,_=>None end.
Lemma interval_join {F}(s:state 64 F) key x y:
slot_interval s key x \/slot_interval s key y ->slot_interval s key(join_intervals x y).
Proof. destruct x as[[l h]|],y as[[m n]|];cbn;auto;intros[(w & K & B)|(w & K & B)];exists w;split;[exact K|lia|exact K|lia]. Qed.
Lemma interval_frame key pre p:Qz3e.framed key p=true ->interval_step key pre p pre.
Proof. intros Check F s t B Run;destruct pre as[[lo hi]|];[|exact Logic.I].
destruct B as(w & K & H);exists w;split;[unfold has_word;rewrite(Qz3e.framed_sound _ _ Check _ _ _ Run Logic.I);exact K|exact H]. Qed.
Lemma interval_value key pre n:interval_step key pre (Assign Local key (Const(n2w n))) (Some(w2n(n2w n:word 64),w2n(n2w n:word 64))).
Proof. intros F s t _ Run;destruct(assignment_state _ _ _ _ Run)as(v & [= <-] & ->);exists(n2w n);split;[apply bind_same|lia]. Qed.
Lemma interval_add key lo hi n:hi+n<dimword 64 ->interval_step key (Some(lo,hi)) (Assign Local key(increment key(n2w n)))(Some(lo+n,hi+n)).
Proof. intros Fit F s t (w & K & B) Run;destruct(assignment_state _ _ _ _ Run)as(v & E & ->);rewrite(increment_eval _ _ _ _ K)in E;injection E as <-.
exists(w+n2w n)%w;split;[apply bind_same|rewrite frame_slot_offset by lia;lia]. Qed.
Lemma interval_seq key lo mid hi p q:interval_step key lo p mid ->interval_step key mid q hi ->interval_step key lo(Seq p q)hi.
Proof. intros L R F s t H Run;destruct(seq_done _ _ _ _ Run)as(u & X & Y);exact(R F u t(L F s u H X)Y). Qed.
Lemma interval_if key lo a b g p q:interval_step key lo p a ->interval_step key lo q b ->interval_step key lo(If g p q)(join_intervals a b).
Proof. intros L R F s t H Run;apply interval_join;destruct(normal_choice_child _ _ _ _ _ Run)as[(_ & E)|(_ & E)];[left;exact(L F s t H E)|right;exact(R F s t H E)]. Qed.
Definition interval_at key pre mark p target post:=forall F(s t:state 64 F),slot_interval s key pre ->
caller_path mark target t p s ->slot_interval t key post.
Lemma interval_done key b mark p:mark p=true ->interval_at key b mark p p b.
Proof. intros Mark F s t B P;inversion P;subst;congruence. Qed.
Lemma interval_then key pre mid post mark target p q:mark(Seq p q)=false ->interval_step key pre p mid ->
interval_at key mid mark q target post ->interval_at key pre mark(Seq p q)target post.
Proof. intros No L R F s t B P;inversion P;subst;try congruence;eapply R;[eapply L;eassumption|eassumption]. Qed.
Lemma interval_bind_other key pre post mark target name sh e q:mark(Dec name sh e q)=false ->key<>name ->
interval_at key pre mark q target post ->interval_at key pre mark(Dec name sh e q)target post.
Proof. intros No Ne IH F s t B P;inversion P;subst;try congruence;eapply IH;[|eassumption].
destruct pre as[[l h]|];[|exact Logic.I];destruct B as(w & K & B);exists w;split;[apply bind_other;[congruence|exact K]|exact B]. Qed.
Lemma interval_bind_const key pre post mark target n sh q:mark(Dec key sh(Const(n2w n))q)=false ->
interval_at key (Some(w2n(n2w n:word 64),w2n(n2w n:word 64))) mark q target post ->
interval_at key pre mark(Dec key sh(Const(n2w n))q)target post.
Proof. intros No IH F s t B P;inversion P;subst;try congruence;match goal with H:eval _ (Const _) = Some _|-_=>injection H as <- end;eapply IH;[|eassumption].
exists(n2w n);split;[apply bind_same|lia]. Qed.
Lemma interval_call_other key pre post mark target name sh f args q:mark(DecCall name sh f args q)=false ->key<>name ->
interval_at key pre mark q target post ->interval_at key pre mark(DecCall name sh f args q)target post.
Proof. intros No Ne IH F s t B P;inversion P;subst;try congruence;eapply IH;[|eassumption].
destruct pre as[[l h]|];[|exact Logic.I];destruct B as(w & K & B);exists w;split;[apply bind_other;[congruence|exact K]|exact B]. Qed.
Local Ltac solve_interval_step:=
first [apply interval_frame;reflexivity|apply interval_value|apply interval_add;vm_compute;reflexivity|
eapply interval_seq;[solve_interval_step|solve_interval_step]|eapply interval_if;[solve_interval_step|solve_interval_step]].
Local Ltac solve_interval_path:=
first [apply interval_done;reflexivity|eapply interval_then;[reflexivity|solve_interval_step|solve_interval_path]|
eapply interval_bind_other;[reflexivity|discriminate|solve_interval_path]|eapply interval_bind_const;[reflexivity|solve_interval_path]|
eapply interval_call_other;[reflexivity|discriminate|solve_interval_path]].
Theorem reflected_recipient_index:
exists b,interval_at(strlit "k") None recipient_mark after_slices
(Seq decode_recipient_choice(Seq write_recipient recipient_suffix)) b /\ b=Some(3,5).
Proof. eexists;split;[solve_interval_path|vm_compute;reflexivity]. Qed.
Theorem reflected_field_count:
exists b,interval_at(strlit "nfields") None (binding_name "lst") after_tx_alloc slices_binding b /\ b=Some(9,14).
Proof. eexists;split;[solve_interval_path|vm_compute;reflexivity]. Qed.
End Qz1de3.

Module Qz1de4.
Import Qzca Qz46.
Import Qzc39 Qz1de0.
Import Qz1de3.
Import Qz159.
Import Qz4da.
Import alignment.
Import Qzd87 Qz4bf Qz4be.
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
Import Qza5 Qza6 Qz66 Qz6f Qz5f Qz6c Qz5a Qz8c Qz8b.
Import Qz397 Qz398 Qz97 Qz196.
Import Qz399.
Import Qz39a Qz39c Qz39e.
Import Qz39f Qz3a0.
Import Qz3a1 Qz1b0 Qz3a2 Qz248 Qz3a5.
Import Qz3a6 Qz1dde Qz1de2 Qz1dd3 Qz65.
Import Qz68 Qz1ddd Qz60 Qz1b.
Definition envelope_fields_decl:=match prefix_target(decl_name "nfields")[]after_tx_alloc with Some q=>q|None=>Skip end.
Definition field_choice:=match envelope_fields_decl with Dec _ _ _ (Seq c _)=>c|_=>Skip end.
Definition envelope_top {F}(s:state 64 F) lo hi:=exists flag addr size tail,
FLOOKUP(locals s)(strlit "top")=Some(panSem.RStruct [ValWord flag;ValWord addr;ValWord size;ValWord tail]) /\
lo<=w2n addr /\w2n addr+w2n size=hi.
Definition full_top_call es:=Call(Some(Some(Local,strlit "top"),None))(strlit "rlp_decode_fully")es:prog 64.
Lemma read_envelope_body {F}(s t:state 64 F) p len es:
mapped s ->w2n p+w2n len<dimword 64 ->extra.OPT_MMAP(eval s) es=Some[ValWord p;ValWord len] ->
evaluate(full_top_call es,s)=(None,t) ->envelope_top t(w2n p)(w2n p+w2n len).
Proof.
intros M End Args Run;destruct(assignment_call _ _ _ _ _ Run)as(vs & pc & ls & sh & v & mid & A & Look & Body & ->).
rewrite Args in A;injection A as <-;rewrite(proj1 M)in Look.
destruct(full_slice_endpoint _ _ _ (guest_full_slice p len pc ls sh (dec_clock s) mid v M Look Body) End)as(f & a & n & -> & Lo & Hi).
exists f,a,n,len;split;[cbn [set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|auto].
Qed.
Theorem envelope_choice_range {F}(s t:state 64 F) p len:
mapped s ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
0<w2n len ->w2n p+w2n len<dimword 64 ->evaluate(field_choice,s)=(None,t) ->
envelope_top t(w2n p)(w2n p+w2n len).
Proof.
intros M P Len Positive End Run;destruct(normal_choice_child _ _ _ _ _ Run)as[(_ & Typed)|(_ & Untyped)].
- destruct(seq_done _ _ _ _ Typed)as(u & Read & Rest).
assert(Add:w2n(p+n2w 1)%w=w2n p+1)by(apply frame_slot_offset;lia).
assert(Sub:w2n(len-n2w 1)%w=w2n len-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n len);lia);reflexivity).
set(es:=[increment(strlit "p")(n2w 1);Op asm.Sub[Var Local(strlit "len");Const(n2w 1)]]:list(exp 64)).
assert(Args:extra.OPT_MMAP(eval s) es=Some[ValWord(p+n2w 1)%w;ValWord(len-n2w 1)%w]).
{ unfold es;cbn [extra.OPT_MMAP];rewrite(increment_eval _ _ _ _ P);cbn [eval extra.OPT_MMAP];rewrite Len;reflexivity. }
destruct(read_envelope_body s u _ _ es M ltac:(rewrite Add,Sub;lia) Args Read)as(f & a & n & z & Top & Low & High).
lazymatch type of Rest with evaluate(?q,_)=_=>pose proof(Qz3e.framed_sound (strlit "top") q eq_refl _ _ _ Rest Logic.I)as Frame end.
exists f,a,n,z;split;[rewrite Frame;exact Top|rewrite Add in Low,High;rewrite Sub in High;lia].
- destruct(normal_choice_child _ _ _ _ _ Untyped)as[(_ & Read)|(_ & Bad)].
+ exact(read_envelope_body s t p len [Var Local(strlit "p");Var Local(strlit "len")] M End ltac:(cbn[extra.OPT_MMAP eval];rewrite P,Len;reflexivity) Read).
+ rewrite evaluate_eqn in Bad;cbn[evaluate_body eval]in Bad;repeat match type of Bad with context[match ?x with _=>_ end]=>destruct x in Bad end;discriminate.
Qed.
Local Definition after_choice:=match envelope_fields_decl with Dec _ _ _ (Seq _ q)=>q|_=>Skip end.
Lemma checked_path_slots {F} mark tgt (t:state 64 F) p s keys:
caller_path mark tgt t p s ->prefix_target mark keys p=Some tgt ->same_slots keys s t.
Proof.
intros Path;induction Path as[Hit|k sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|k sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];intros Check name InName;[reflexivity|..].
- cbn [prefix_target]in Check;rewrite Off in Check;destruct(existsb _ _)eqn:B in Check;[discriminate|].
rewrite(IH Check name InName);exact(unshadowed keys k st st v B name InName).
- cbn [prefix_target]in Check;rewrite Off in Check;destruct(_ && _)%bool eqn:B in Check;[|discriminate].
apply andb_true_iff in B as(_ & All);rewrite forallb_forall in All;rewrite(IH Check name InName);exact(Qz3e.framed_sound name a (All name InName) _ _ _ Step Logic.I).
- cbn [prefix_target]in Check;rewrite Off in Check;destruct(existsb _ _)eqn:B in Check;[discriminate|].
rewrite(IH Check name InName);exact(unshadowed keys k st mid v B name InName).
Qed.
Local Example top_slot_path:prefix_target(binding_name "lst")[strlit "top"]after_choice=Some slices_binding.
Proof. reflexivity. Qed.
Definition top_at(pr:prog 64):=forall F(s b:state 64 F) p len,
mapped s ->has_word s(strlit "p")p ->has_word s(strlit "len")len ->
0<w2n len ->w2n p+w2n len<dimword 64 ->caller_path(binding_name "lst")slices_binding b pr s ->
envelope_top b(w2n p)(w2n p+w2n len).
Local Lemma choice_to_slices:top_at(Seq field_choice after_choice).
Proof.
intros F s b p len M P Len Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Run:evaluate(field_choice,s)=(None,?u),Tail:caller_path _ _ _ after_choice ?u|-_=>
destruct(envelope_choice_range s u p len M P Len Pos End Run)as(f & a & n & tail & Top & Bounds);
exists f,a,n,tail;split;[rewrite(checked_path_slots _ _ _ _ _ _ Tail top_slot_path (strlit "top")(or_introl eq_refl));exact Top|exact Bounds] end.
Qed.
Local Lemma top_seq p q:Qz3e.framed(strlit "p")p=true ->Qz3e.framed(strlit "len")p=true ->top_at q ->top_at(Seq p q).
Proof.
intros PP LL Next F s b addr len M P L Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Run:evaluate(p,s)=(None,?u),Tail:caller_path _ _ _ q ?u|-_=>
apply(Next F u b addr len (mapped_preserved _ _ _ _ Run M));[unfold has_word;rewrite(Qz3e.framed_sound _ _ PP _ _ _ Run Logic.I);exact P|unfold has_word;rewrite(Qz3e.framed_sound _ _ LL _ _ _ Run Logic.I);exact L|exact Pos|exact End|exact Tail] end.
Qed.
Local Lemma top_decl k sh e q:k<>strlit "p" ->k<>strlit "len" ->top_at q ->top_at(Dec k sh e q).
Proof.
intros NP NL Next F s b addr len M P L Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Tail:caller_path _ _ _ q (set_var k ?v s)|-_=>exact(Next F (set_var k v s) b addr len M (bind_other s k v _ _ NP P)(bind_other s k v _ _ NL L) Pos End Tail) end.
Qed.
Theorem envelope_slice_origin:top_at after_tx_alloc.
Proof.
cbv [after_tx_alloc binding_continuation transaction_alloc prefix_target binding_name rlp_decoder function_body guestFn_decode_transaction_rlp body].
repeat first[exact choice_to_slices|apply top_seq;[reflexivity|reflexivity|]|apply top_decl;[discriminate|discriminate|]].
Qed.
End Qz1de4.

Module Qz1de5.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz1 Qz1017 Qz126e Qz1247 Qz93e Qz100e Qz100d Qz101c Qz7e Qz19d.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1dc8 Qz191 Qz10c6 Qz1de4 Qz1a2 Qz31f Qz195d.
Definition initial_authority(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "authority")|_=>false end.
Definition calls_setter(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")|_=>false end.
Definition selection_boundary(p:prog 64):=match p with Seq (If (Cmp asm.NotEqual (Var Local k) _) _ _) (Seq (If _ _ _) _) =>bool_decide(k=strlit "cid_ok")|_=>false end.
Definition authority_locals:=match authorizations_loop with While _ (Dec _ _ _ (Dec _ _ _ b))=>b|_=>Skip end.
Definition selection_site:=List.hd Skip(List.filter selection_boundary(subs authority_locals)).
Definition selection_test:=match selection_site with Seq q _=>q|_=>Skip end.
Definition valid_authority_guard:exp 64:=Cmp asm.NotEqual(Var Local(strlit "authority"))(panLang.Const(n2w 0)).
Definition valid_authority_body:=match selection_site with Seq _ (Seq(If _ b _) _)=>b|_=>Skip end.
Definition authority_bump:=match selection_site with Seq _ (Seq _ b)=>b|_=>Skip end.
Example selection_shapes:
inside_mark initial_authority calls_setter authorizations_loop=true /\
List.filter initial_authority(subs authorizations_loop)=[Dec(strlit "authority")One(panLang.Const(n2w 0))authority_locals] /\
first_mark_before_call selection_boundary(strlit "htab_set")authority_locals=Some selection_site /\
prefix_target selection_boundary [strlit "authority"] authority_locals=Some selection_site /\
selection_site=Seq selection_test(Seq(If valid_authority_guard valid_authority_body Skip)authority_bump) /\
allcalls(strlit "htab_set")selection_test=[] /\allcalls(strlit "htab_set")authority_bump=[] /\
keeps_local(strlit "authority")valid_authority_body &&nobind(strlit "authority")valid_authority_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem selection_before_scoped_setter {F} root(head u:state 64 F) q args key:
inside_mark initial_authority calls_setter root=true ->
List.filter initial_authority(subs root)=[Dec(strlit "authority")One(panLang.Const(n2w 0))authority_locals] ->
lreach root head q u ->calls_here q(strlit "htab_set")args ->has_word u(strlit "authority")key ->
exists before chosen,lreach root head selection_site before /\
has_word before(strlit "authority")(n2w 0) /\evaluate(selection_test,before)=(None,chosen) /\
has_word chosen(strlit "authority")key /\key<>n2w 0 /\lreach valid_authority_body chosen q u.
Proof.
intros Inside Names Site Here Key;destruct selection_shapes as(_ & _ & Prefix & Slots & Shape & NoSelect & NoBump & Keep).
assert(Mark:calls_setter q=true)by(destruct q;try contradiction;destruct Here as[-> _];reflexivity).
destruct(lexical_enclosing_site _ _ _ _ _ _ Inside Site Mark)as(node & s & I & Scope & Path).
assert(List.In node(List.filter initial_authority(subs root)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Scope)|exact I]).
rewrite Names in H;destruct H as[<-|[]].
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> & _)|(v & [= <-] & Rest)];[contradiction|].
destruct(first_mark_run _ _ _ _ _ _ _ _ Prefix Rest Here)as(before & P & Tail).
pose proof(checked_path_slots _ _ _ _ _ _ P Slots (strlit "authority")(or_introl eq_refl))as Z.
cbn[set_var set_locals locals]in Z;rewrite FLOOKUP_UPDATE in Z.
assert(At:lreach root head selection_site before).
{ eapply join_lexical_paths;[exact Scope|];eapply join_lexical_paths;[eapply lrs;[apply lr0|apply l_dec;reflexivity]|exact(caller_path_lexical _ _ _ _ _ P)]. }
rewrite Shape in Tail;destruct(lreach_seq _ _ _ _ _ Tail)as[(-> & _)|[Left|(chosen & E & Next)]];[contradiction| |].
{ pose proof(allcalls_reach _ _ _ _ _ _ Left Here)as Bad;rewrite NoSelect in Bad;contradiction. }
destruct(lreach_seq _ _ _ _ _ Next)as[(-> & _)|[Gate|(s1 & _ & Wrong)]];[contradiction| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Wrong Here)as Bad;rewrite NoBump in Bad;contradiction. }
destruct(lreach_if _ _ _ _ _ _ Gate)as[(-> & _)|(w & Test & Body)];[contradiction|].
destruct(negb(bool_decide(w=n2w 0)))eqn:Take.
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Body Here)as Bad;contradiction. }
assert(Actual:has_word chosen(strlit "authority")key)by(unfold has_word in *;rewrite(lreach_lkeep _ _ _ _ _ Keep Body)in Key;exact Key).
exists before,chosen;split;[exact At|split;[exact Z|split;[exact E|split;[exact Actual|split;[|exact Body]]]]].
intros ->;cbn[valid_authority_guard eval]in Test;rewrite Actual in Test;injection Test as <-;discriminate Take.
Qed.

Theorem selection_before_setter {F}(head u:state 64 F) q args key:
lreach authorizations_loop head q u ->calls_here q(strlit "htab_set")args ->has_word u(strlit "authority")key ->
exists before chosen,lreach authorizations_loop head selection_site before /\
has_word before(strlit "authority")(n2w 0) /\evaluate(selection_test,before)=(None,chosen) /\
has_word chosen(strlit "authority")key /\key<>n2w 0 /\lreach valid_authority_body chosen q u.
Proof.
exact(selection_before_scoped_setter authorizations_loop head u q args key (proj1 selection_shapes)(proj1(proj2 selection_shapes))).
Qed.
End Qz1de5.

Module Qz1de6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz1 Qz1017 Qz126e Qz1247 Qz93e Qz100e Qz100d Qz101c Qz7e Qz19d.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1dc8 Qz191 Qz10c6 Qz1de4 Qz1a2 Qz31f Qz195d.

Import Qz1de5 Qz3c Qz1b Qz1853 Qz486 Qz30c Qz16db Qz3 Qz17 Qz2ff Qz5 Qz46 Qz50 Qz1c92 Qz1c93 Qz66d Qz67b.
Import SourceSemantics Parameters.
Definition selector_guard(p:prog 64):=match p with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition selector_left(p:prog 64):=match p with If _ b _=>b|_=>Skip end.
Definition nonce_test:=selector_left selection_test.
Definition capture_authority:=selector_left nonce_test.
Definition recovered_test:=match capture_authority with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition recovery_warm:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "rec")]:prog 64.
Definition check_after_warm:=match selector_left recovered_test with Seq _ q=>q|_=>Skip end.
Definition accepted_test:=match check_after_warm with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition auth_arg:exp 64:=Var Local(strlit "auth").
Example selection_ast:
selection_test=If(selector_guard selection_test)nonce_test Skip /\
nonce_test=If(selector_guard nonce_test)capture_authority Skip /\
capture_authority=DecCall(strlit "rec")One(strlit "recover_authority")[auth_arg]recovered_test /\
recovered_test=If(selector_guard recovered_test)(Seq recovery_warm check_after_warm) Skip /\
check_after_warm=DecCall(strlit "ok")One(strlit "validate_authorization_checks")[auth_arg;Var Local(strlit "rec")]accepted_test /\
accepted_test=If(selector_guard accepted_test)(Assign Local(strlit "authority")(Var Local(strlit "rec")))Skip.
Proof. repeat split;reflexivity. Qed.

Lemma changed_guard {F} g body(s t:state 64 F):
evaluate(If g body Skip,s)=(None,t) ->s<>t ->lchild(If g body Skip)s body s /\evaluate(body,s)=(None,t).
Proof.
intros E D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(l_branch g body Skip s w V)as Branch;destruct(negb _)in Branch,E.
- exact(conj Branch E).
- rewrite evaluate_eqn in E;injection E as Eq;contradiction.
Qed.

Import Qz31a Qz1840 Qz316 Qz319 Qz2f4 Qz5dc Qz78e Qz5dd Qz5db Qz40a Qz5d9 Qz43b.
Definition marked_selection(p:prog 64):=check_marks [] p &&writes_other_heap p &&excludes_site mem_init_mark after_memory_init p.
Example selection_floors:marked_selection recovered_test=true /\marked_selection valid_authority_body=true /\
forallb(excluded_entry calls_setter writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem selection_recovers_key {F}(s t:state 64 F)key:
mapped s ->has_word s(strlit "authority")(n2w 0) ->evaluate(selection_test,s)=(None,t) ->
has_word t(strlit "authority")key ->key<>n2w 0 ->
exists ls z,lreach selection_test s capture_authority s /\
Qz7e.entry_call s(strlit "recover_authority")[auth_arg]recovery_body ls One /\
evaluate(recovery_body,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord key)),z) /\
forall low,allocated_through low(globals z) ->allocated_through low(globals t).
Proof.
intros M Zero Run Chosen Nz.
destruct selection_ast as(A & B & C & D & E & G).
assert(Diff:s<>t)by(intros <-;unfold has_word in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
rewrite A in Run;destruct(changed_guard _ _ _ _ Run Diff)as(Edge1 & Next).
rewrite B in Next;destruct(changed_guard _ _ _ _ Next Diff)as(Edge2 & Capture).
assert(Path:lreach selection_test s capture_authority s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(normal_bind_clock _ _ _ _ _ s t Capture)as Tick.
destruct(normal_bind _ _ _ _ _ _ _ Capture)as(vs & body & ls & rt & val & z & endst & Args & Look & Recover & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "recover_authority")=Some([(strlit "auth",One)],(recovery_body,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as -> _ ->|discriminate].
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in *.
pose proof Tail as Save;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Recover)(proj1 M))as CodeZ.
unfold has_word in Chosen;rewrite leave_local_other in Chosen by discriminate.
assert(MidZero:has_word mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros <-;unfold has_word in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite D in Tail;destruct(changed_guard _ _ _ _ Tail Diff2)as(_ & Sequence).
destruct(sequence_normal_parts _ _ _ _ Sequence)as(check & Warm & Checked).
assert(Keep:forall k,FLOOKUP(locals check)k=FLOOKUP(locals mid)k).
{ intro k;exact(keeps_local_sound k (recovery_warm,mid) eq_refl _ _ Warm (or_introl eq_refl)). }
rewrite E in Checked;destruct(normal_bind _ _ _ _ _ _ _ Checked)as(vv & fn & ll & shape & ok & y & fin & _ & _ & _ & Accept & ->).
rewrite leave_local_other in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in *.
assert(ZeroLast:has_word last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros <-;unfold has_word in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(changed_guard _ _ _ _ Accept Diff3)as(_ & Assign).
destruct(local_assignment _ _ _ _ Assign)as(w & Read & Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as <-;injection Chosen as ->.
exists ls,z;split;[exact Path|split;[exists vs;auto|split;[exact Recover|]]].
intros low Init;apply(resuming_marked_heap_floor recovered_test mid _ low None CodeZ eq_refl eq_refl eq_refl Init Save Logic.I).
Qed.

Import Qz31c Qz1d Qz5e3 Qz43b Qz43c Qz1ad Qz319 Qz2f4 Qz12c7 Qz9ff Qz1a3 Qz4b Qz162.
Definition rec_binding(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "recover_authority")|_=>false end.
Example recovery_caller_sources:
forallb(excluded_entry rec_binding writer_family)(functions guestAst)=true /\
forallb(excluded_entry rec_binding init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem setter_recovery_history {F}(start head u:state 64 F) q args key:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start authorizations_loop head ->
lreach authorizations_loop head q u ->calls_here q(strlit "htab_set")args ->has_word u(strlit "authority")key ->
exists before ls z,lreach authorizations_loop head capture_authority before /\
Qz7e.entry_call before(strlit "recover_authority")[auth_arg]recovery_body ls One /\
evaluate(recovery_body,set_locals ls(dec_clock before))=(Some(panSem.Return(ValWord key)),z) /\
clock u<=clock z /\heap_ptr_at before key /\sourceBase<=w2n key /\aligned 3 key /\
heap_ptr_at z(heap_next key(n2w 24)) /\w2n key+24<=w2n(heap_next key(n2w 24))<=w2n heap_limit /\
(forall a,query_words key 20 a ->contained_word key 24 a) /\allocated_through (w2n key+24)(globals u).
Proof.
intros M Base Global Site Here Key.
destruct(selection_before_setter head u q args key Site Here Key)as(before & chosen & Visit & Zero & E & Selected & Nz & Suffix).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Global(lreach_reached _ _ _ _ Visit)))as Mb.
destruct(selection_recovers_key before chosen key Mb Zero E Selected Nz)as(ls & z & Path & En & Recover & Floor).
assert(Caller:lreach authorizations_loop head capture_authority before).
{ refine(join_lexical_paths _ _ _ _ _ _ _ Path);rewrite(proj1(proj2(proj2(proj2(proj2 selection_shapes)))))in Visit.
exact(lrs _ _ _ _ _ _ Visit(l_seql _ _ _)). }
pose proof(reached_trans _ _ _ _ _ _ Global(lreach_reached _ _ _ _ Caller))as At.
assert(HereRec:calls_here capture_authority(strlit "recover_authority")[auth_arg])by(split;reflexivity).
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At HereRec En)as GlobalRec.
destruct(source_selected_heap rec_binding (proj1 recovery_caller_sources)(proj2 recovery_caller_sources)
eq_refl eq_refl eq_refl start before capture_authority M Base eq_refl At)as(hp & H & Low & Cap & Al).
assert(NZ:ValWord key<>ValWord(n2w 0))by(intro Bad;injection Bad as Eq;contradiction).
destruct(successful_authority_at_entry_heap (set_locals ls(dec_clock before)) z hp _ Mb H Al Cap Recover NZ)as(Val & Top & Size).
injection Val as <-.
destruct(successful_authority_region start _ z _ M Base GlobalRec Recover NZ)as(gate & k & _ & Val & _ & _ & _ & _ & _ & Cover).
injection Val as <-.
assert(After:allocated_through(w2n key+24)(globals chosen))by(apply Floor;exists(heap_next key(n2w 24));auto).
assert(Mc:mapped chosen)by(exact(mapped_preserved _ _ _ _ E Mb)).
assert(HereSet:calls_setter q=true)by(destruct q;try contradiction;destruct Here as[-> _];reflexivity).
assert(AtSetter:allocated_through(w2n key+24)(globals u)).
{ refine(runtime_heap_floor valid_authority_body chosen (w2n key+24) (proj1 Mc) _ calls_setter (proj2(proj2 selection_floors)) eq_refl eq_refl After q u (lreach_reached _ _ _ _ Suffix) HereSet).
intros p y xs VisitReset Reset;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) valid_authority_body chosen p y (proj1 Mc) eq_refl VisitReset)as Off.
destruct p;cbn[calls_here]in Reset;try contradiction;destruct Reset as[-> _];discriminate Off. }
exists before,ls,z;split;[exact Caller|split;[exact En|split;[exact Recover|split;[|exact(conj H(conj Low(conj Al(conj Top(conj Size(conj Cover AtSetter))))))] ]]].
pose proof(path_clock_bound _ _ _ _(lreach_reached _ _ _ _ Suffix))as T.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ Path) HereRec En)as R.
pose proof(reached_return_time _ _ _ _ R)as Time;rewrite E,Recover in Time;cbn[snd]in Time;lia.
Qed.




Theorem recovery_after_loop_head {F}(head before:state 64 F) initial key:
mapped head ->heap_ptr_at head initial ->w2n initial<=w2n heap_limit ->
lreach authorizations_loop head capture_authority before ->heap_ptr_at before key ->w2n initial<=w2n key.
Proof.
intros M H Cap Path Ptr.
assert(Floor:pointer_property(above_floor(w2n initial))head)by(exists initial;exact(conj H(conj(N.le_refl _)Cap))).
assert(Seen:pointer_property(above_floor(w2n initial))before).
{ refine(runtime_heap_floor authorizations_loop head (w2n initial) (proj1 M) _ rec_binding (proj1 recovery_caller_sources)
eq_refl eq_refl Floor capture_authority before (lreach_reached _ _ _ _ Path) eq_refl).
intros p y xs Visit Reset;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) authorizations_loop head p y (proj1 M) eq_refl Visit)as Off.
destruct p;cbn[calls_here]in Reset;try contradiction;destruct Reset as[-> _];discriminate Off. }
destruct Seen as(h & P & Bound & _);unfold heap_ptr_at in Ptr;rewrite Ptr in P;injection P as <-;exact Bound.
Qed.
End Qz1de6.

Module Qz1de7.
Import Qzd62.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qz1853 Qz1d90 Qz6af Qz9fd Qzc2d Qzd60 Qz9f7 Qz67b Qz5c4 Qz162 Qz4b Qz46.
Open Scope N_scope.

Import Qz1c93 Qz1c92 Qz3 Qz1 Qz7e Qzd65 Qz17 Qz1d Qz19d Qz2ff Qz66d.

Import Qz1dce Qz66e Qz1d91.


Import Qz1dcf Qz1dd0 Qz1dc8 Qz1dd1 Qz1de5 Qz1de6 Qz1dac Qz1dc6 Qz1233 Qz100d Qz126e Qz1247 Qzfcc Qz101c Qz654 Qz31f Qz1a3 Qz466 Qz974 Qz45b.
Definition auth_while(p:prog 64):=match p with While _ _=>true|_=>false end.
Example direct_loop_checks:inside_mark auth_while calls_setter after_set_for=true /\
List.filter auth_while(subs after_set_for)=[authorizations_loop].
Proof. vm_compute;split;reflexivity. Qed.




Import Qzefa Qz1444.
Theorem direct_setter_peer_end {F}(start gate:state 64 F)site xs written second:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start after_set_for gate ->
w2n written+88<=w2n second ->has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
calls_here site(strlit "htab_set")xs ->
forall u body ls rt out t,lreach after_set_for gate site u ->authorization_tables u written second ->
Qz7e.entry_call u(strlit "htab_set")xs body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->
(forall tab key,has_word(set_locals ls(dec_clock u))(strlit "t")tab ->has_word u(strlit "authority")key ->authorization_array_end u tab<=w2n key) ->
authorization_tables t written second /\forall peer,(peer=written \/peer=second) ->
~has_word(set_locals ls(dec_clock u))(strlit "t")peer ->authorization_array_end t peer=authorization_array_end u peer.
Proof.
intros M Base Root Order W S Here u body ls rt out t Lex Pair Enter Run Good Bounds.
assert(Mark:calls_setter site=true)by(destruct site;try contradiction;destruct Here as[-> _];reflexivity).
destruct(lexical_enclosing_site auth_while calls_setter after_set_for gate u site (proj1 direct_loop_checks) Lex Mark)
as(loop & head & On & Prior & Path).
assert(In:List.In loop(List.filter auth_while(subs after_set_for)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Prior)|exact On]).
rewrite(proj2 direct_loop_checks)in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Prior))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
destruct pair_local_scope as(_ & Wk & Sk).
assert(Wh:has_word head(strlit "written")written)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Wk Prior);exact W).
assert(Sh:has_word head(strlit "set_for")second)by(unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Sk Prior);exact S).
destruct(delegation_setter_operands head u site xs body ls rt written second Mh Wh Sh Path Here Enter)
as(-> & tab & key & Choice & Auth & Tab & Key & V).
set(e:=set_locals ls(dec_clock u))in *.
pose proof(path_mapped _ _ _ _ Mh(lreach_reached _ _ _ _ Path))as Mu.
destruct(setter_completed_return e t out (proj1 Mu)Run Good)as(rv & ->).
destruct(setter_recovery_history start head u site xs key M Base Global Path Here Auth)
as(before & rl & z & _ & _ & _ & _ & _ & Low & _ & _ & _ & Query & ceil & Ptr & High & _).
pose proof(Bounds tab key Tab Auth)as End.
pose proof(authorization_tables_floor u written second ceil Pair Ptr)as Below.
destruct Pair as(hp & a & d & H & A & Cap & Group).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
set(X:=below_owns prefix_base written).
assert(Gr:instance_group e hp X [auth_row written a;auth_row second d]).
{ apply(group_data_frame u e hp hp _ _ Group ltac:(lia) eq_refl eq_refl);reflexivity. }
pose proof(proj1(proj1(proj1 Gr _ (or_introl eq_refl))))as WrittenBase.
change(sourceBase<=w2n written)in WrittenBase.
assert(Fits:forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n (-> & ->);change(w2n prefix_base)with 88;change sourceBase with 2701131776 in WrittenBase;lia. }
assert(KeyLow:88<=w2n key)by(change sourceBase with 2701131776 in Low;lia).
assert(Ne:written<>second)by(intros Eq;rewrite Eq in Order;lia).
assert(Stable:forall r top,instance_ready u hp r ->instance_ready t top r ->
authorization_array_end t(table_address r)=authorization_array_end u(table_address r)).
{ intros r top Old New;unfold authorization_array_end;rewrite(read_reusable_instance _ _ _ (fresh_instance_is_reusable _ _ _ Old)),
(read_reusable_instance _ _ _ (fresh_instance_is_reusable _ _ _ New));reflexivity. }
destruct Choice as[->| ->].
- pose proof(authorization_array_end_apart e hp (auth_row written a) key (proj1(proj1 Gr _ (or_introl eq_refl)))End)as Apart.
destruct(set_with_peer e t hp X (auth_row written a)(auth_row second d)key (n2w 1) rv Gr Ne Fits KeyLow High eq_refl Apart Query
H A Cap Mu Tab Key V Run)as(top & a' & Top & Al & Size & New & _).
split;[exists top,a',d;exact(conj Top(conj Al(conj(proj2 Size)New)))|].
intros peer [->| ->] Other;[contradiction|].
exact(Stable _ top (proj1(proj1 Group _ (or_intror(or_introl eq_refl)))) (proj1(proj1 New _ (or_intror(or_introl eq_refl))))).
- pose proof(authorization_array_end_apart e hp (auth_row second d) key (proj1(proj1 Gr _ (or_intror(or_introl eq_refl))))End)as Apart.
destruct(set_with_peer e t hp X (auth_row second d)(auth_row written a)key (n2w 1) rv (flip_pair e hp X _ _ Gr)
ltac:(change(second<>written);congruence) Fits KeyLow High eq_refl Apart Query H A Cap Mu Tab Key V Run)as(top & d' & Top & Al & Size & New & _).
split;[exists top,a,d';exact(conj Top(conj Al(conj(proj2 Size)(flip_pair t top X _ _ New))))|].
intros peer [->| ->] Other;[|contradiction].
exact(Stable _ top (proj1(proj1 Group _ (or_introl eq_refl))) (proj1(proj1 New _ (or_intror(or_introl eq_refl))))).
Qed.
End Qz1de7.

Module Qz1de8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qzfb8 Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefd Qz657 Qzd6c Qz17c2 Qz51 Qz50 Qz1250 Qz5 Qz7e Qzd78 Qz9fa Qz19d.
Import lemmas.
Import Qz19f7 Qzf0b Qzd66 Qzc30 Qz183 Qz6b0 Qz889 Qzd6b Qz1627 Qze7e Qz481 Qz482 Qz1247.

Definition code_peer_catalog {F}(s:state 64 F) written second a d:=
exists bs tx msg fence first owns buf,runtime_tables_owning s bs tx msg fence first owns /\
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) /\w2n buf+52<=w2n tx /\w2n buf+52<=w2n written /\
owns buf 52 /\forall peer,List.In peer [auth_row written a;auth_row second d] ->forall c k,
instance_segments peer c k ->exists base n,owns base n /\w2n base<=w2n c /\w2n c+k<=w2n base+n.

Theorem code_fixed_peers {F}(s t:state 64 F) hp written second a d rv:
let pair:=[auth_row written a;auth_row second d] in mapped s ->w2n written<=w2n second ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_group s hp (below_owns prefix_base written)pair ->code_peer_catalog s written second a d ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\instance_group t top (below_owns prefix_base written)pair.
Proof.
intros pair M Order H A Cap Group (bs & tx & msg & fence & first & owns & buf & Tables & Sk & Gap & Old & Buf & Cover) Run.
destruct Tables as(h & os & fs & ws & Hp & _ & _ & _ & Room & _ & _ & _ & _ & Ts & _ & Tx & _ & Rows & _).
unfold heap_ptr_at in Hp;rewrite H in Hp;injection Hp as <-.
set(spec:=Build_record_table 40 52 56 8).
assert(I:List.In spec tx_rows)by(cbn;tauto).
destruct(row_binding_member s tx _ _ spec Tx I)as(pre & target & post & Where & (Slot & _)).
assert(T:List.In target((os++fs)++ws)).
{ apply List.in_or_app;left;apply List.in_or_app;right;rewrite Where;apply List.in_or_app;right;now left. }
destruct(proj1 Rows target T)as(Ready & Away).
destruct(code_lookup_physical_frame s t hp tx buf target rv M H A Cap Sk Gap ltac:(pose proof(w2n_lt fence);lia) Ts Slot Ready
(fun c k Seg=>Away buf 52 c k Buf Seg) Run)as((top & Top & Al & Size) & _ & Keep).
exists top;split;[exact Top|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(group_data_frame s t hp top _ pair Group (proj1 Size) D B).
intros row c k cell In Seg Inside;pose proof(proj1(proj1 Group row In))as R.
pose proof(proj1(instance_span s hp row c k R Seg))as Low.
destruct R as(Base & Width & Wide & Contents).
destruct(table_contents_segments s hp _ _ _ _ Contents Base Wide c k Seg)as(L & Len & Hi).
destruct(Cover row In c k Seg)as(base & n & O & Lo & End).
apply(Keep c k cell L Len Hi);[right;destruct In as[<-|[<-|[]]];cbn[auth_row table_address]in Low;lia| |exact Inside].
intros x m Part;destruct(Away base n x m O Part);[left|right];lia.
Qed.

Theorem code_peer_frame {F}(s t:state 64 F) hp written second a d rv:
let pair:=[auth_row written a;auth_row second d] in mapped s ->w2n written<=w2n second ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_group s hp (below_owns prefix_base written)pair ->code_peer_catalog s written second a d ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->authorization_tables t written second.
Proof.
intros pair M Order H A Cap Gr Catalog Run.
destruct(code_fixed_peers s t hp written second a d rv M Order H A Cap Gr Catalog Run)
as(top & Pt & Al & Size & New);exists top,a,d;auto.
Qed.


Import Qz1233 Qz100d Qz2ff Qz1a3 Qz31f.
Definition reached_code_catalog {F} root(gate:state 64 F)site xs written second:=
forall u b ls rt,lreach root gate site u ->Qz7e.entry_call u(strlit "get_code")xs b ls rt ->
forall hp a d,heap_ptr_at u hp ->instance_group u hp (below_owns prefix_base written)
[auth_row written a;auth_row second d] ->code_peer_catalog(set_locals ls(dec_clock u))written second a d.
Theorem code_pair_invocation {F} root(gate:state 64 F)site xs written second:
mapped gate ->w2n written<=w2n second ->reached_code_catalog root gate site xs written second ->
preserves_lexical_invocation root gate(fun t=>authorization_tables t written second)site(strlit "get_code")xs.
Proof.
intros M Order Catalog u b ls rt out t Path Pair Enter Run Good.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Path))as Mu.
pose proof(entry_body _ _ _ _ _ _ (proj1 Mu)Enter)as Id.
change(b=function_body guestFn_get_code)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in *.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct Enter as(vs & _ & L & _);rewrite(proj1 Mu)in L;exfalso.
exact(no_dispatch_nonfee_error (strlit "get_code") ltac:(vm_compute;reflexivity) _ _ _ _ L e t err(proj1 Mu)Run). }
destruct Ret as(v & ->);destruct Pair as(hp & a & d & H & A & Cap & Gr).
specialize(Catalog u _ ls rt Path Enter hp a d H Gr).
apply(code_peer_frame e t hp written second a d v Mu Order H A Cap);[|exact Catalog|exact Run].
apply(group_data_frame u e hp hp _ _ Gr ltac:(lia) eq_refl eq_refl);reflexivity.
Qed.
End Qz1de8.

Module Qz1de9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qzfb8 Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qzefd Qz657 Qzd6c Qz17c2 Qz51 Qz50 Qz1250 Qz5 Qz7e Qzd78 Qz9fa Qz19d.
Theorem warm_fixed_peers {F}(s t:state 64 F) child warm hp written second a b out:
let pair := [auth_row written a;auth_row second b] in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
gas_cell s child 168=Word(table_address warm) ->
reusable_instance_ready s hp warm ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_group s hp (below_owns prefix_base written)pair ->
(forall row,List.In row pair ->apart_from(instance_segments row)warm) ->
evaluate(function_body guestFn_warm_address,s)=(out,t) ->finish_or_error out ->
exists top,heap_ptr_at t top /\aligned 3 top /\w2n top<=w2n heap_limit /\
instance_group t top (below_owns prefix_base written)pair.
Proof.
intros pair M Ev Slot Ready H Al Lim Group Peers Run Good.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr") err _ _ Run)as(label & e & u & At & -> & _).
pose proof(guest_excluded raises_evm dispatch_nonfee dispatch_nonfee_closed
_ _ _ _ warm_address_lookup ltac:(vm_compute;reflexivity))as Ch.
pose proof(excluded_reach _ _ dispatch_nonfee_closed _ _ _ _ (proj1 M) Ch At)as Bad;discriminate Bad. }
destruct Ret as(v & ->).
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>returning_sequence _ _ s t v Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(body & ls & rt & rv & z & En & Body & Eu).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ body ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & -> & Etab & Ht).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & Hk).
destruct(checked_scalar_call_argument s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)
as(vw & _ & _ & Hv).
assert(Etr:tab=table_address warm).
{ pose proof(load_glob_w s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in *.
assert(Me2:mapped e2)by exact M.

assert(Ready2:reusable_instance_ready e2 hp warm).
{ destruct Ready as(Base & Width & Wide & Contents);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame s e2 hp hp _ _ _ (table_lanes warm)_ Contents ltac:(lia) Width eq_refl eq_refl eq_refl);reflexivity. }
destruct(setter_keeps_frontier (w2n hp)e2 z _ Me2 (ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Body Logic.I)as(top & Pt & Size).
destruct(setter_keeps_heap_alignment e2 z _ Me2 (ex_intro _ hp(conj H Al))Body Logic.I)as(h & P & At);rewrite Pt in P;injection P as <-.
pose proof(read_only_sound(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Const(n2w 0)))eq_refl u t _
ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz & _ & Bz & _).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' & _ & Bt' & _).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).

exists top;split;[unfold heap_ptr_at;rewrite Gt;exact Pt|split;[exact At|split;[exact(proj2 Size)|]]].
apply(group_data_frame s t hp top _ pair Group (proj1 Size) Dmt Bmt).
intros row base n cell In Seg Inside;destruct(proj1(proj1 Group row In))as(Base & Width & Wide & Contents).
destruct(table_contents_segments s hp _ _ _ _ Contents Base Wide base n Seg)as(L & Len & Hi).
assert(Apart:apart_from(fun c k=>c=base /\k=n)warm)by(intros c k x m (-> & ->) Part;exact(Peers row In _ _ _ _ Seg Part)).
rewrite Mt;exact(reusable_set_segment e2 z hp warm kw vw rv Ready2 H Lim Me2 Ht Hk Hv Body
base n cell L Len Hi (proj1(apart_as_segments _ _)Apart base n(conj eq_refl eq_refl))Inside).
Qed.

Theorem warm_peer_frame {F}(s t:state 64 F) child warm hp written second a b out:
let pair := [auth_row written a;auth_row second b] in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
gas_cell s child 168=Word(table_address warm) ->
reusable_instance_ready s hp warm ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
instance_group s hp (below_owns prefix_base written)pair ->
(forall row,List.In row pair ->apart_from(instance_segments row)warm) ->
evaluate(function_body guestFn_warm_address,s)=(out,t) ->finish_or_error out ->
authorization_tables t written second.
Proof.
intros pair M Active Slot Ready H A Cap Gr Peers Run Good.
destruct(warm_fixed_peers s t child warm hp written second a b out M Active Slot Ready H A Cap Gr Peers Run Good)
as(top & Pt & Al & Max & Preserved).
exists top,a,b;exact(conj Pt(conj Al(conj Max Preserved))).
Qed.
End Qz1de9.

Module Qz1dea.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1073 Qzc7e Qzcdb Qz1072 Qz191 Qz248 Qz2c8 Qz51 Qz100d Qz100e Qz101c Qz31f Qz7e.
Open Scope N_scope.
Import Qz46b.

Import Qz320 Qz1738.
Lemma marked_lexical_edge {F} mark p(s:state 64 F)q u:lchild p s q u ->mark q=true ->immediate_mark mark p=true.
Proof.
intros Edge Seen;destruct Edge;cbn[immediate_mark];try exact Seen;try solve[apply Bool.orb_true_iff;auto].
destruct(negb _)in Seen;apply Bool.orb_true_iff;auto.
Qed.
Theorem lexical_parent {F} mark parent root(s:state 64 F) q u:
mark root=false ->forallb parent(collect_sites(immediate_mark mark)root)=true ->
lreach root s q u ->mark q=true ->
exists p v,lreach root s p v /\lchild p v q u /\parent p=true.
Proof.
intros Off Parents Visit On;inversion Visit as[|p v q0 u0 Before Edge];subst;[congruence|].
exists p,v;split;[exact Before|split;[exact Edge|]].
rewrite forallb_forall in Parents.
apply Parents;apply(ProofBatch0073.Qz1738.selected_lexical_site _ _ _ _ _ Before).
exact(marked_lexical_edge _ _ _ _ _ Edge On).
Qed.
End Qz1dea.

Module Qz1deb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz19d Qz22 Qz10bc Qz103d Qz93e Qz1072 Qzc82 Qz103e Qz101c Qz100e Qzc7e Qzc7d Qz7e Qz31f Qz100d Qz1 Qz1d Qz17 Qz5 Qz3 Qz1a3 Qz437 Qz60f Qz865 Qz869 Qz4b Qz162 Qz63 Qz104c Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz10c0 Qz46c Qz320 Qz2f4 Qz29d Qzfdc Qz4d Qz4c Qz7f Qzdb Qz436 Qz5f2 Qz431 Qzfd7 Qz2f5 Qz46 Qz39b.
Import Qz10e0 Qz1c7 Qz1a2 Qzc7d.
Import Qz10ec Qz10ed Qz34b Qz2ff Qz10bd Qz400 Qz3ad.
Import Qz65a Qz10c9 Qzfe4 Qz634 Qz10e8 Qz10d6 Qz1b45 Qz5da Qz5db Qz40a Qzfe9 Qzfe7 Qz659.
Import Qz10cd Qza5 Qz10e9 Qz10ea Qz191 Qz50.
Import Qz12dd Qz1b49 Qz1b4a Qz1b4b Qzbe7 Qzbe8 Qz10ee Qz106f Qz10e3 Qzb8f.
Import Qz10c6 Qz1738 Qz73d Qze6d Qz70 Qz159.

Import Qz1dea Qz194 Qzc21 Qz2f9 Qz46b.
Definition address_key(create:bool):=if create then strlit "ct" else strlit "sender".
Definition address_fn(create:bool):=if create then strlit "compute_contract_address" else strlit "recover_sender_with_chain_id".










Definition address_mark create(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=address_fn create)|_=>false end.




Local Lemma singleton_parent {F} mark root(s:state 64 F) q u parent:
mark root=false ->collect_sites(immediate_mark mark)root=[parent] ->
lreach root s q u ->mark q=true ->exists v,lreach root s parent v /\lchild parent v q u.
Proof.
intros Off Only At Seen.
destruct(lexical_parent mark(fun p=>true)root s q u Off ltac:(rewrite Only;reflexivity) At Seen)as(p & v & Before & E & _).
pose proof(ProofBatch0073.Qz1738.selected_lexical_site _ _ _ _ _ Before(marked_lexical_edge _ _ _ _ _ E Seen))as Member.
rewrite Only in Member;destruct Member as[<-|[]];eauto.
Qed.
End Qz1deb.

Module Qz1dec.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qz1 Qz1017 Qz126e Qz1247 Qz93e Qz100e Qz100d Qz101c Qz7e Qz19d.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1dc8 Qz191 Qz10c6 Qz1de4 Qz1a2 Qz31f Qz195d.

Import Qz1de5 Qz3c Qz1b Qz1853 Qz486 Qz30c Qz16db Qz3 Qz17 Qz2ff Qz5 Qz46 Qz50 Qz1c92 Qz1c93 Qz66d Qz67b.
Import SourceSemantics Parameters.
Import Qz5f2 Qz1de6 Qz1dac Qz1deb Qz320 Qz46b Qz1738 Qz1dea.
Definition warm_name_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "warm_address")|_=>false end.
Definition warm_sequence(p:prog 64):=match p with Seq a _=>warm_name_site a|_=>false end.
Definition warm_test(p:prog 64):=match p with If _ a _=>warm_sequence a|_=>false end.






Import Qz12c7 Qz1a3 Qz1d Qz162 Qz4b Qz1250 Qz17c7.
End Qz1dec.

Module Qz1ded.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1d91 Qz17c7 Qzd60 Qz9fd Qzc2d Qz9f7 Qz67b Qz1853 Qz1 Qz2a0 Qz4b Qz162 Qz1d90 Qzdb Qz17 Qz7e Qz177a Qze1d Qz6af Qz45b Qze7e Qz866 Qz2f4 Qz5 Qz3.
Open Scope N_scope.
Local Opaque evaluate guest_table.

(* Keep both local tables, including their relocated arrays, across warming. *)
Theorem warm_authorization_pair {F}(s t:state 64 F) child warm hp key written second a b out:
let pair := [auth_row written a;auth_row second b] in
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
gas_cell s child 168=Word(table_address warm) ->has_word s(strlit "addr")key ->
truncate_row s hp warm ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
table_bytes warm<=24 ->aligned 3 key ->w2n key+24<=w2n hp ->
apart_from(fun c k=>c=key /\k=24)warm ->
instance_group s hp (below_owns prefix_base written)pair ->
(forall row,List.In row pair ->apart_from(instance_segments row)warm) ->
evaluate(function_body guestFn_warm_address,s)=(out,t) ->finish_or_error out ->
exists stop moved,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit /\
table_address moved=table_address warm /\truncate_row t stop moved /\
instance_group t stop (below_owns prefix_base written)pair /\
(forall row,List.In row pair ->apart_from(instance_segments row)moved).
Proof.
intros pair M Ev Slot K Tr H Al Lim Width Ak End Apart Group Peers Run Good.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(exception_origin (strlit "EvmErr") err _ _ Run)as(label & e & u & At & -> & _).
pose proof(guest_excluded raises_evm dispatch_nonfee dispatch_nonfee_closed
_ _ _ _ warm_address_lookup ltac:(vm_compute;reflexivity))as Ch.
pose proof(excluded_reach _ _ dispatch_nonfee_closed _ _ _ _ (proj1 M) Ch At)as Bad;discriminate Bad. }
destruct Ret as(v & ->).
destruct(warm_address_linked s t child warm hp key v M Ev Slot K Tr H Al Lim Width Ak End Apart Run)
as(stop & moved & Top & Al' & Span & Addr & _ & _ & Row & Move & Keep & Dom & Byte).
assert(Bounds:forall r,List.In r pair ->forall base n,instance_segments r base n ->
88<=w2n base /\24<=n /\w2n base+n<=w2n hp).
{ intros r In;destruct(proj1(proj1 Group r In))as(Base & _ & Wide & Contents).
exact(table_contents_segments s hp _ _ _ _ Contents Base Wide). }
exists stop,moved;split;[exact Top|split;[exact Al'|split;[exact Span|split;[exact Addr|split;[exact Row|split]]]]].
- apply(group_data_frame s t hp stop _ pair Group (proj1 Span) Dom Byte).
intros r base n cell In Seg Inside;destruct(Bounds r In _ _ Seg)as(L & Size & Hi).
apply(Keep _ _ _ L Size Hi);[intros c k x m (-> & ->) Part;exact(Peers r In _ _ _ _ Seg Part)|exact Inside].
- intros r In;apply Move;[exact(Peers r In)|intros c k Seg;exact(proj2(proj2(Bounds r In c k Seg)))].
Qed.
End Qz1ded.

Module Qz1dee.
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
Import Qz5e2 Qz436 Qz435 Qz43a Qz400.
Import Qz5e3 Qz4c6 Qz5e5 Qz46c Qz46b Qz63.
Import panLang.
Import Qz5e6 Qz3a5 Qz4d6 Qzdcb Qz320 Qz431 Qz17.
Import Qzeb1 Qz972 Qzeb0 Qz50 Qz34f.
Definition warm_body_mark(p:prog 64):=match p with Seq a _=>warm_set_site a|_=>false end.
Definition warm_named(f:funname):=bool_decide(f=strlit "warm_address").
Definition warm_bound(p:prog 64):=match p with DecCall _ _ f _ _=>warm_named f|_=>false end.
Local Abbreviation warm_body:=(function_body guestFn_warm_address).
Example warm_entry_origins:sole_parent warm_set_site warm_body /\origins_checked warm_body_mark no_origin warm_named /\
forallb(excluded_entry warm_bound(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1dee.

Module Qz1def.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1da5 Qz1d8e Qz1da6 Qz1da7 Qz1d8d Qz6c4 Qz6af Qz1da8 Qz1da9 Qz1d90 Qz464 Qz162 Qz4b Qz16e9 Qz101c Qz1d Qz1a3 Qz19d Qz7e Qz31f Qz100d Qz1c84 Qz100e Qz1 Qz2f4 Qz431 Qz1247 Qz1c81 Qz1c80 Qz17f5 Qz17 Qz5 Qz3 Qz2ff Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate.


Import extra.
Import Qz8c Qz1daa Qz1dad Qz1d91 Qz1dac.
Import Qz93e Qz1dae Qz1dc3 Qz1853 Qzc2d Qz9fd Qz67b Qz680 Qz9f7.

Import Qz1dc5 Qz1dc6 Qz1dc7 Qz1dc9 Qz1dca Qz52 Qz4b3 Qz466 Qz1233 Qz51 Qz50 Qz45f Qzdf8 Qz2f9.
Import Qz2b8 Qz1dcb Qz6c3 Qz4c9 Qz6c6 Qz2f5 Qz352 Qz5c4 Qz46 Qz2bf Qz4c7 Qz195d.
Import Qz1dec Qz1dcc Qz1ded Qz17c7 Qze1d Qz177a Qzdb Qzd60.
Import Qz1dee Qzeb1 Qz46c Qz320 Qz46b Qz2b7 Qz972 Qz7f Qzd78 Qz9fa Qz1da4 Qz16e9 Qz1250 Qz973 Qzd6c Qz12c7.
Definition warm_registration {F}(en:state 64 F):=forall site u xs b ls rt,
reached deleg_body en site u ->calls_here site(strlit "warm_address")xs ->
Qz7e.entry_call u(strlit "warm_address")xs b ls rt ->
let e:=set_locals ls(dec_clock u) in
exists hp child warm,heap_ptr_at e hp /\w2n hp<=w2n heap_limit /\
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) /\gas_cell e child 168=Word(table_address warm) /\
reusable_instance_ready e hp warm /\
(forall gate written second a d,lreach deleg_body en after_set_for gate ->lreach after_set_for gate site u ->
has_word gate(strlit "written")written ->has_word gate(strlit "set_for")second ->
instance_group u hp (below_owns prefix_base written)[auth_row written a;auth_row second d] ->
forall row,List.In row [auth_row written a;auth_row second d] ->apart_from(instance_segments row)warm).

(* The guest uses this operand only at the first statement of warm_address. *)
Definition warm_operand(p:prog 64):=match p with
|panLang.Call _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_)
|DecCall _ _ f (panLang.Load One(Op asm.Add[Var Global g;Const off])::_) _=>
bool_decide(f=strlit "htab_set")&&bool_decide(g=strlit "ev")&&bool_decide(off=n2w 168)
|_=>false end.
Example warm_setter_parent:sole_parent warm_operand(function_body guestFn_warm_address).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem registered_warm_setter {F}(start en st:state 64 F)site key value b ls rt:
mapped start ->reached Qz1d.entry_call start deleg_body en ->warm_registration en ->
reached deleg_body en site st ->calls_here site(strlit "htab_set")[gas_load(strlit "ev")168;key;value] ->
Qz7e.entry_call st(strlit "htab_set")[gas_load(strlit "ev")168;key;value]b ls rt ->
exists hp row,set_ready(set_locals ls(dec_clock st))hp row.
Proof.
intros M Root Rows At Here Enter;pose proof(path_code _ _ (proj1 M) _ _ Root)as Ce.
assert(Mark:warm_operand site=true)by(destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct warm_setter_parent as((D & P) & Only & _).
destruct(reached_incoming _ _ _ D P deleg_body en st site Ce eq_refl eq_refl At Mark)
as(q & s & R & Edge & [Match|(f & args & loc & sh & Bad & _)]);[|discriminate Bad].
pose proof(reached_selected _ _ _ _ _ (proj1 M) (reached_trans _ _ _ _ _ _ Root R) Match)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(child_run(Seq(panLang.Call(Some(None,None))(strlit "htab_set")(table_arguments warm_addresses))(panLang.Return(Const(n2w 0))))s site st)in Edge.
inversion Edge;subst;try discriminate Mark.
destruct warm_entry_origins as(_ & (Db & Pb) & _).
destruct(reached_incoming _ _ _ Db Pb deleg_body en st (function_body guestFn_warm_address) Ce eq_refl eq_refl R eq_refl)
as(caller & u & Visit & _ & [Bad|(f & args & loc & sh & Name & Call & In & Est)]);[discriminate Bad|].
unfold warm_named in Name;apply bool_decide_spec in Name;subst f.
destruct(Rows _ _ _ _ _ _ Visit Call In)as(hp & child & row & H & Max & Ev & Slot & Ready & _).
subst st;set(x:=set_locals loc(dec_clock u))in *.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root R))as Mx.
destruct(checked_scalar_call_argument x _ _ b ls rt _ _ _ 0%nat(strlit "t")(gas_load(strlit "ev")168)(proj1 Mx) Enter hs_lookup eq_refl eq_refl)
as(tab & _ & Rd & T).
pose proof(load_glob_w x _ child 168 tab Ev Rd)as WordAt;rewrite Slot in WordAt;injection WordAt as <-.
exists hp,row;split;[exact Mx|split;[exact T|split;[exact H|split;[exact Max|]]]].
destruct Ready as(Base & Width & Wide & Contents);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(reusable_contents_frame x (set_locals ls(dec_clock x)) hp hp _ _ _ (table_lanes row)_ Contents ltac:(lia) Width eq_refl eq_refl eq_refl);reflexivity.
Qed.

Import Qz1dc2 Qz1627 Qzf0b Qz889 Qz6b0 Qz183 Qzd6b.
End Qz1def.

Module Qz1df0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz17 Qz1d Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz101c Qz1247 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.
Import Qz634 Qz93e Qz5d9 Qz5f9 Qz5da Qz5db Qz40a Qz126e Qz2f4 Qz431 Qz1c93.
Inductive recovery_buffer:=signing_buffer|hash_buffer|point_buffer|address_buffer.
Definition buffer_key which:=strlit(match which with signing_buffer=>"buf"|hash_buffer=>"h"|point_buffer=>"pt"|address_buffer=>"addr" end).
Definition buffer_width which:N:=match which with signing_buffer=>128|hash_buffer=>32|point_buffer=>64|address_buffer=>24 end.
Definition alloc_binding(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end.
Definition buffer_binding which(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=buffer_key which)&&bool_decide(f=strlit "alloc")|_=>false end.
Definition use_buffer which(p:prog 64):=match p with
|StoreByte _ _=>match which with signing_buffer=>true|_=>false end
|Call _ f _|DecCall _ _ f _ _=>match which with
|signing_buffer=>existsb(fun n=>bool_decide(f=strlit n))["rlp_put_u256";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header"]
|hash_buffer=>bool_decide(f=strlit "keccak256")
|point_buffer=>bool_decide(f=strlit "secp256k1_recover")
|address_buffer=>bool_decide(f=strlit "memcpy") end
|_=>false end.
Definition buffer_tail which:=match List.find(buffer_binding which)(subs recovery_body)with Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition selected_allocation which:=DecCall(buffer_key which)One(strlit "alloc")[panLang.Const(n2w(buffer_width which))](buffer_tail which).
Example buffer_checks which:
inside_mark(buffer_binding which)(use_buffer which)recovery_body=true /\
filter(buffer_binding which)(subs recovery_body)=[selected_allocation which] /\
keeps_local(buffer_key which)(buffer_tail which)&&nobind(buffer_key which)(buffer_tail which)=true /\
use_buffer which(selected_allocation which)=false.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.
Example alloc_floor_checks:output_tail_floor_check recovery_body=true /\
forallb(excluded_entry alloc_binding Qz5da.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem recovery_buffer_at_use {F} which (en u:state 64 F) q low:
code en=guest_table ->allocated_through low(globals en) ->
lreach recovery_body en q u ->use_buffer which q=true ->
exists buf,has_word u(buffer_key which)buf /\ low<=w2n buf /\ w2n buf+buffer_width which<=w2n heap_limit.
Proof.
intros C Floor Lex Use;destruct(buffer_checks which)as(Inside & Sites & Safe & Off).
destruct(lexical_enclosing_site _ _ _ _ _ _ Inside Lex Use)as(bind & pre & Mark & Visit & Tail).
assert(I:In bind(filter(buffer_binding which)(subs recovery_body)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Mark]).
rewrite Sites in I;destruct I as[<-|[]].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Visit Tail)as[[-> _]|(b & ls & rt & val & z & Entry & Run & _ & _ & Rest)];[change(use_buffer which(selected_allocation which)=true)in Use;congruence|].
destruct(observed_output_floor alloc_binding recovery_body en pre _ low (proj2 alloc_floor_checks) C (proj1 alloc_floor_checks)
Floor (lreach_reached _ _ _ _ Visit) eq_refl)as(hp & H & Low & Cap).
pose proof(lreach_code _ _ _ _ C Visit)as Cp.
destruct(entry_locals pre _ _ b ls rt _ _ _ [ValWord(n2w(buffer_width which))] Cp alloc_lookup_fields Entry eq_refl)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(heap_alloc_return st z(n2w(buffer_width which))val Cp eq_refl Run)as(base & V & Room & Limit & -> & _)end.
change(heap_ptr_at pre base)in V;unfold heap_ptr_at in V;rewrite H in V;injection V as <-.
exists hp;split;[unfold has_word;rewrite(lreach_lkeep _ _ _ _ _ Safe Rest);apply setv_here|].
specialize(Room Cap);assert(Fit:buffer_width which<dimword 64)by(destruct which;vm_compute;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.


Import Qz1009 Qz1250 Qz2b7.
Theorem recovery_copy_older_word {F}(en u:state 64 F) q xs b ls rt cell:
code en=guest_table ->allocated_through (w2n cell+8)(globals en) ->
lreach recovery_body en q u ->calls_here q(strlit "memcpy")xs ->
Qz7e.entry_call u(strlit "memcpy")xs b ls rt ->
table_writes_separate b(set_locals ls(dec_clock u))cell.
Proof.
intros C Floor Lex Here Entry.
assert(Use:use_buffer address_buffer q=true)by(destruct q;try contradiction;destruct Here as[-> _];reflexivity).
destruct(recovery_buffer_at_use address_buffer en u q _ C Floor Lex Use)as(dst & D & Low & Cap).
pose proof(allcalls_reach _ _ _ _ _ _ Lex Here)as I.
change(In xs [[Var Local(strlit "addr");Op asm.Add[Var Local(strlit "h");Const(n2w 12)];Const(n2w 20)]])in I.
destruct I as[<-|[]].
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(lreach_code _ _ _ _ C Lex)as Cu.
destruct(checked_scalar_call_argument u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry Fn eq_refl eq_refl)as(w & -> & Ew & W).
destruct(checked_scalar_call_argument u _ _ _ _ _ _ _ _ 2%nat _ _ Cu Entry Fn eq_refl eq_refl)as(n & _ & Ev & Nw).
change(has_word u(strlit "addr")w)in Ew;change(has_word u(strlit "addr")dst)in D.
unfold has_word in D,Ew;rewrite D in Ew;injection Ew as <-.
change(Some(ValWord(n2w 20))=Some(ValWord n))in Ev;injection Ev as <-.
apply(memcpy_separate_range _ dst 20 cell W Nw);[vm_compute;reflexivity| |now left].
change(w2n dst+24<=w2n heap_limit)in Cap;pose proof(w2n_lt heap_limit);lia.
Qed.
End Qz1df0.

Module Qz1df1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz17 Qz1d Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz101c Qz1247 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.
Import Qz634 Qz93e Qz5d9 Qz5f9 Qz5da Qz5db Qz40a Qz126e Qz2f4 Qz431 Qz1c93.
Import Qz434 Qz5e2 Qz1d Qz43a Qz436 Qz22 Qz435 Qz400 Qz5dc Qz78e.
Definition authorization_observer(p:prog 64):=match p with
|Call _ f _=>bool_decide(f=strlit "keccak256")
|DecCall k _ f _ _=>bool_decide(f=strlit "keccak256")||(bool_decide(k=strlit "written")&&bool_decide(f=strlit "htab_new"))
|_=>false end.
Lemma authorization_early_exclusion:forallb(excluded_entry authorization_observer early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma authorization_writer_exclusion:forallb(excluded_entry authorization_observer Qz43b.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_authorization_observer {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site authorization_observer early_calls a=true ->authorization_observer p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ authorization_early_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem authorization_runtime_layout {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
authorization_observer p=true ->reached Qz1d.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u) /\keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(skip_before_authorization_observer first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_authorization_observer sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_authorization_observer sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
split;[|exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3)].
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ authorization_observer authorization_writer_exclusion Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.

Import Qz1df0 Qz1250 Qz6a2 Qz3fc Qz3fa Qz39b Qz45b Qz484 Qz482 Qz481 Qz6cb.
Definition recovery_hash_out(xs:list(exp 64)):=match nth_error xs 2 with
|Some(Var Local k)=>bool_decide(k=strlit "h")|_=>false end.
Example recovery_hash_output_check:forallb recovery_hash_out(allcalls(strlit "keccak256")recovery_body)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recovery_hash_older_word {F}(start en u t:state 64 F) q xs b ls rt out cell:
mapped start ->base_addr start=n2w sourceBase ->reached Qz1d.entry_call start recovery_body en ->
allocated_through (w2n cell+8)(globals en) ->w2n sponge_frontier<=w2n cell ->
lreach recovery_body en q u ->calls_here q(strlit "keccak256")xs ->
Qz7e.entry_call u(strlit "keccak256")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(out,t) ->finish_or_error out ->memory t cell=memory u cell.
Proof.
intros M Base Root Floor Above Lex Here Entry Run Flow.
pose proof(path_code _ _ (proj1 M) _ _ Root)as Ce.
pose proof(lreach_code _ _ _ _ Ce Lex)as C.
assert(Use:use_buffer hash_buffer q=true)by(destruct q;try contradiction;destruct Here as[-> _];reflexivity).
assert(Mark:authorization_observer q=true)by(destruct q;try contradiction;destruct Here as[-> _];reflexivity).
destruct(recovery_buffer_at_use hash_buffer en u q _ Ce Floor Lex Use)as(dst & D & Low & Cap).
destruct(proj2(authorization_runtime_layout start u q M Base Mark
(reached_trans _ _ _ _ _ _ Root(lreach_reached _ _ _ _ Lex))))as(St & Pad & Al & Ap & Sr & Pr).
pose proof(proj1(forallb_forall _ _) recovery_hash_output_check xs (allcalls_reach _ _ _ _ _ _ Lex Here))as Arg.
assert(Third:nth_error xs 2=Some(Var Local(strlit "h"))).
{ clear -Arg;unfold recovery_hash_out in Arg;destruct(nth_error xs 2)as[e|];try discriminate Arg;destruct e;try discriminate Arg.
lazymatch goal with |- Some(Var ?sc _)=_=>destruct sc end;try discriminate Arg;apply bool_decide_spec in Arg;congruence. }
pose proof Entry as(vs & Av & Look & _).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite C in Look;exfalso.
exact(evm_safe_callee_sound 6 _ Qz6cb.hash_avoids_evm_error _ _ _ _ Look (set_locals ls(dec_clock u)) t err C Run). }
destruct(checked_scalar_call_argument u _ _ _ _ _ _ _ _ 2%nat _ _ C Entry k_decls eq_refl Third)as(w & -> & Ew & W).
change(has_word u(strlit "h")w)in Ew;change(has_word u(strlit "h")dst)in D.
unfold has_word in D,Ew;rewrite D in Ew;injection Ew as <-.
destruct(Qz1c7b.entry3 u _ _ _ _ _ _ _ _ _ _ C k_decls Av Entry)as(ptr & nw & hash & _ & _ & Loc).
set(e:=set_locals ls(dec_clock u))in *.
assert(Nw:has_word e(strlit "n")(n2w(w2n nw)))by(unfold e;rewrite n2w_w2n,Loc;reflexivity).
change(w2n dst+32<=w2n heap_limit)in Cap.
refine(word_keccak256_preserves_frame e t sponge_state_address sponge_pad_address dst (w2n nw) rv C St Pad W Nw
(w2n_lt _) Al Ap ltac:(pose proof(w2n_lt sponge_frontier);lia) ltac:(pose proof(w2n_lt sponge_frontier);lia)
ltac:(pose proof(w2n_lt heap_limit);lia) Run (word_points_to cell(memory u cell)) _ eq_refl).
unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros x Cell Over;change(x=cell)in Cell;subst x;lia.
Qed.
End Qz1df1.

Module Qz1df2.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz2f4 Qzee1 Qz46b Qz5 Qz3 Qz1 Qz1d Qz7e Qz1242 Qz1244 Qz124f Qz13a5 Qz13ab Qz17 Qz2ff Qz1a3 Qz31f Qz1247 Qz13ac Qz1b9c Qz2fe Qz100d Qz168c Qze5 Qz4b Qz19d.
Open Scope N_scope.
Definition product_body:=function_body guestFn_u256_mulmod.
Definition division_boundary(f:funname):=bool_decide(f=strlit "divmnu").
Definition product_helpers:=map strlit["u256_to_digits";"u256_mul_full";"u256_mod";"udivmod";"u256_divmod";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"mul64x64";"nlz32";"trap_with";"u256_lt";"u256_limb";"u256_is_zero";"u256_sub"].
Definition product_helper f:=existsb(fun k=>bool_decide(k=f))product_helpers.
Definition product_check:=fcheck division_boundary wreq1 spT product_helper statT.
Definition product_allowed f:=division_boundary f || product_helper f.
Definition product_excluded(p:prog 64):=match p with
|Store de _=>match ev_offset de with Some _=>true|_=>false end
|StoreByte _ _=>true
|DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")
|_=>false end.
Example product_checked:
chk division_boundary wreq1 spT product_helper statT [] [] [] product_body=true /\
forallb product_check product_helpers=true /\ root_keeps product_body=true /\
excludes_site product_excluded product_allowed product_body=true /\
forallb(excluded_entry product_excluded product_allowed)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example product_division_route:route_root_ok product_body div_route dv_call Qz2fe.scan_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem product_division_lengths {F}(start en s:state 64 F) p xs:
mapped start ->reached Qz1d.entry_call start product_body en ->okG scratchStart statT en ->
reached product_body en p s ->calls_here p(strlit "divmnu")xs ->
p=divide_call /\xs=division_args /\exists mm n,has_word s(strlit "mm")mm /\has_word s(strlit "n")n /\1<=w2n n<=8 /\w2n n<=w2n mm /\w2n mm<=16.
Proof.
intros M Origin Rooms At Here.
pose proof(path_mapped _ _ _ _ M Origin)as Me;pose proof(proj1 Me)as C.
assert(Sel:dv_call p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[dv_call];apply bool_decide_spec;reflexivity).
pose proof(reached_selected dv_call _ _ _ _ C At Sel)as I.
assert(G:guest_sites dv_call product_body=[divide_call])by(exact(proj1 dv_sites_eq)).
rewrite G in I;destruct I as[<-|[]];split;[reflexivity|split;[destruct Here as[_ <-];reflexivity|]].
destruct(recover_route_at _ _ _ _ _ _ _ (proj1 div_route_ok)product_division_route C At)as(scan & R & Route).
destruct(arith_division_count true en scan C R)as(buf & k & _ & K & K16).
pose proof(arith_divisor_nonzero true start en scan(proj1 M)Origin R)as Nz.
refine(divmnu_site_lengths product_body en scan s k C (path_mapped _ _ _ _ Me R) R _ K K16 Nz Route).
intros ws W;pose proof(okG_reached scratchStart product_body en C ltac:(vm_compute;reflexivity)Rooms _ _ R (strlit "u256_ws")640 ws(or_introl eq_refl)W);
change scratchStart with 2952790016 in *;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Qz1df2.

Module Qz1df3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import list.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1df2 Qz1246 Qz1247 Qz2fe Qz13ac Qz1 Qz5 Qz3 Qz7e Qz1242 Qz1244 Qzcb0 Qzee1 Qz1245 Qz1241 Qz124f.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma division_word_stores {F}(s u:state 64 F) bd ls rt de dv dst v mm n:
code s=guest_table ->okG scratchStart statT s ->has_word s(strlit "mm")mm ->has_word s(strlit "n")n ->
1<=w2n n<=8 ->w2n n<=w2n mm ->w2n mm<=16 ->
(forall x span a,In(x,span)[(local_arg "q",128);(local_arg "r",64)] ->eval s x=Some(ValWord a) ->w2n a+span<=scratchStart) ->
Qz7e.entry_call s(strlit "divmnu")division_args bd ls rt ->
reached bd(set_locals ls(dec_clock s))(Store de dv)u ->ev_offset de=None ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->
w2n dst+8*LENGTH(flatten v)<=scratchStart.
Proof.
intros Cs G Hmm Hn N18 Nm M16 Rooms En Rs K D V.
pose proof(entry_sok _ _ _ _ _ _ Cs En) as So.
destruct En as(vs & Args & L & Cl).
unfold division_args in Args;cbn [List.map Qz2fe.local_arg extra.OPT_MMAP eval] in Args.
unfold has_word in Hmm,Hn;rewrite Hmm,Hn in Args.
destruct(FLOOKUP(locals s)(strlit "q")) as[vq|] eqn:Q;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "r")) as[vr|] eqn:Rr;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "u")) as[vu|] eqn:Uu;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "v")) as[vv|] eqn:Vv;[|discriminate Args].
injection Args as <-.
assert(Dd:FLOOKUP guest_table(strlit "divmnu")=Some(div_params,(function_body guestFn_divmnu,One))) by(vm_compute;reflexivity).
rewrite Cs in L;destruct(point_dispatch _ _ _ _ Dd _ _ _ _ L) as(-> & ->).
lazymatch type of Rs with reached _ ?st _ _=>set(e:=st) in * end.
assert(Le:forall x,FLOOKUP(locals e)x=FLOOKUP(FEMPTY |++ ZIP(MAP fst div_params,[vq;vr;vu;ValWord mm;vv;ValWord n]))x) by reflexivity.
assert(O:okH scratchStart dv_env e).
{ intros x c p0[Eq|[Eq|[]]] Lx;injection Eq as <- <-;rewrite Le in Lx;cbn [div_params List.map list.MAP list.ZIP] in Lx;rewrite FLOOKUP_FUPDATE_LIST in Lx;cbn in Lx.
- injection Lx as ->;exact(Rooms _ _ _(or_introl eq_refl)Q).
- injection Lx as ->;exact(Rooms _ _ _(or_intror(or_introl eq_refl))Rr). }
assert(Lm:FLOOKUP(locals e)(strlit "m")=Some(ValWord mm)) by(rewrite Le;cbn [div_params List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ln:FLOOKUP(locals e)(strlit "n")=Some(ValWord n)) by(rewrite Le;cbn [div_params List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Oi:iok dv_ie e).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as <- <- <-;[exists mm;split;[exact Lm|lia]|exists n;split;[exact Ln|lia]]. }
assert(Rl:rok dv_rl e).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as <- <-;rewrite Lm in La;rewrite Ln in Lb;injection La as <-;injection Lb as <-;exact Nm. }
exact(divmnu_call_stores e u scratchStart de dv dst v Cs ltac:(vm_compute;reflexivity) O Oi Rl So G Rs K D V).
Qed.
End Qz1df3.

Module Qz1df4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1698 Qz1697 Qz1244 Qz1242 Qz5d6 Qz5eb Qz1d Qz1ce Qz8 Qz437 Qz4 Qz2f4 Qz431 Qz7e Qz19d Qz31f Qz5 Qz3 Qz17 Qz2ff Qz4b Qz22.
Open Scope N_scope.
Local Opaque evaluate.
Definition product_site (p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_mulmod")|_=>false end.
Example product_after_setup:forallb(excluded_entry product_site fork_startup)(functions guestAst)=true /\
init_spine product_site fork_startup 14 main_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem product_site_static_rooms input ctxt s0 k p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0)p s ->product_site p=true ->
okG scratchStart statT s.
Proof.
intros D Site Mark.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qz437.declaration_base _ _ _ D).
pose proof(declared_precompile_rooms _ _ D)as Init.
destruct(reach_first _ _ _ _ Site)as[(<- & <-)|(body & main & Edge & Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & Args & Lookup & Time);unfold lookup_code in Lookup;
rewrite(proj1 M),entry_declaration in Lookup;
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup]end.
destruct product_after_setup as(Closed & Scan).
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in * end.
destruct(skipped_init_spine product_site fork_startup 14 main_body main p s
Closed (proj1 M)Scan Mark Within)as(ready & Boot & At).
pose proof(returning_startup_installs_static_rooms main ready M Base Init Boot)as Rooms.
pose proof(mapped_preserved _ _ _ _ Boot (M:mapped main))as Ready.
exact(okG_reached (w2n heap_limit)post_fork ready (proj1 Ready)(proj2(proj2 portable_precompiles_after_startup)) Rooms p s At).
Qed.
End Qz1df4.

Module Qz1df5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import list.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1a2 Qz1df2 Qz1df3 Qz1df4 Qz1242 Qz124f Qz13a5 Qz2fe Qz13ac Qz1bca Qz1244 Qz2f4 Qz1d Qz31f Qz7e Qz19d Qz1a3 Qz17 Qz2ff Qz5 Qz3 Qz1 Qz5e4 Qz2b7 Qzfbd Qzee1 Qzee6 Qz117c Qz437 Qz22.
Open Scope N_scope.
Local Opaque evaluate guest_table fcheck.
Theorem product_writes {F}(start en:state 64 F) addr:
mapped start ->reached Qz1d.entry_call start product_body en ->okG scratchStart statT en ->
scratchStart<=w2n addr ->table_writes_separate product_body en addr.
Proof.
intros M Origin Rooms High.
pose proof(path_code _ _ (proj1 M) _ _ Origin)as C.
destruct product_checked as(Root & All & Stable & Ex & Cl).
assert(HG:forall p s,reached product_body en p s ->okG scratchStart statT s)by(exact(okG_reached scratchStart product_body en C Stable Rooms)).
assert(Fall:forall f,product_helper f=true ->product_check f=true).
{ intros f Good;unfold product_helper in Good;apply existsb_exists in Good as(k & K & Eq);
apply bool_decide_spec in Eq;subst k;exact((proj1(forallb_forall product_check product_helpers))All f K). }
assert(Empty:okH scratchStart [] en)by(intros x c a[]).
assert(Shapes:sok [] en)by(intros x sh G;discriminate G).
assert(Stop:forall p s,reached product_body en p s ->product_excluded p=false)by(intros;eapply excluded_reach;eassumption).
assert(Alloc:forall y sh args tl s,reached product_body en(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tl s At;pose proof(Stop _ _ At)as Bad;discriminate Bad. }
assert(Hd:scratchStart<dimword 64)by(vm_compute;reflexivity).
apply writes_safe_separate;intros q u Visit;pose proof(Stop _ _ Visit)as No;destruct q;try exact Logic.I.
2:{ discriminate No. }
intros dst v Dest Value.
cbn[product_excluded]in No;destruct(ev_offset e)eqn:Off;[discriminate No|].
assert(Bound:w2n dst+8*LENGTH(flatten v)<=scratchStart).
{ destruct(reached_split division_boundary product_body en _ _ Visit)as[(b0 & u0 & A)|(b0 & u0 & p & st & f & xs & b & ls & rt & A & Here & W & Entry & Path)].
- exact(act_store division_boundary wreq1 spT product_helper statT scratchStart product_body en [] [] C Hd(N.le_refl _) Alloc Root HG Empty Shapes Fall b0 u0 _ _ u dst v A Off Dest Value).
- unfold division_boundary in W;apply bool_decide_spec in W;subst f.
pose proof(act_reached _ _ _ _ _ _ _ A)as At;pose proof(path_code _ _ C _ _ At)as Cs.
destruct(product_division_lengths start en st p xs M Origin Rooms At Here)as(-> & -> & mm & n & Hmm & Hn & N18 & Nm & M16).
destruct(act_wcall division_boundary wreq1 spT product_helper statT scratchStart product_body en [] [] C Hd(N.le_refl _) Alloc Root HG Empty Shapes Fall b0 u0 _ st _ _ A Here eq_refl)as(rs & Req & Ranges).
rewrite divmnu_req in Req;injection Req as <-.
exact(division_word_stores st u b ls rt _ _ dst v mm n Cs (HG _ _ At) Hmm Hn N18 Nm M16 Ranges Entry Path Off Dest Value). }
rewrite LENGTH_length in Bound;apply outside_misses;[lia|right;lia].
Qed.
Local Transparent guest_table.
Theorem initialized_product_writes input ctxt s0 k p st xs b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start p st ->calls_here p(strlit "u256_mulmod")xs ->
Qz7e.entry_call st(strlit "u256_mulmod")xs b ls rt ->scratchStart<=w2n addr ->
table_writes_separate b(set_locals ls(dec_clock st))addr.
Proof.
intros D start At Here Entry High.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Mark:product_site p=true)by(destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity).
pose proof(product_site_static_rooms input ctxt s0 k p st D At Mark)as Rooms.
assert(Fn:FLOOKUP guest_table(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(product_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Entry as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (path_code _ _ (proj1 M)_ _ At) Fn Look)as ->.
exact(product_writes start _ addr M (call_lift _ _ _ _ _ _ _ _ _ At Here Entry _ _ (reached_root _ _)) Rooms High).
Qed.
End Qz1df5.

Module Qz1df6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz19d Qz1bca Qz1a3 Qz31f Qz5 Qz3 Qz1 Qz1242 Qz124f Qz13a5 Qz1c75 Qz1690 Qz2f4 Qzee1 Qz7e Qz2b7 Qz16b1 Qz1250 Qz168c Qz100d Qz46.
Open Scope N_scope.
Definition curve_names:=["alloc";"bit_length64";"bswap64";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"max";"mod_half";"mod_sub";"modinv_bin";"secp256k1_decompress_r";"trap_with";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_eq";"u256_from_be";"u256_is_zero";"u256_limb";"u256_lt";"u256_sub"].
Definition curve_helpers:=map strlit curve_names.
Definition in_curve f:=existsb(fun k=>bool_decide(k=f))curve_helpers.
Definition curve_boundary f:=bool_decide(f=strlit "u256_mulmod") || bool_decide(f=strlit "u256_to_be32").
Definition curve_req f (xs:list(exp 64)):=if bool_decide(f=strlit "u256_mulmod")then Some [] else wreq1 f xs.
Definition curve_spec f:=gspec f.
Definition curve_body:=function_body guestFn_secp256k1_recover.
Definition curve_check:=fcheck curve_boundary curve_req curve_spec in_curve [].
Definition curve_descendants:=curve_helpers++map strlit["u256_to_be32";"st_be32";"st_be64";"u256_mulmod";"u256_mul_full";"u256_to_digits";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"mul64x64";"nlz32";"u256_divmod";"u256_mod";"udivmod"].
Definition curve_allowed f:=existsb(fun k=>bool_decide(k=f))curve_descendants.
Definition ev_store(p:prog 64):=match p with Store de _=>match ev_offset de with Some _=>true|_=>false end|_=>false end.
Example curve_rooms_checked:
chk curve_boundary curve_req curve_spec in_curve [] [] [(strlit "out",64)] [] curve_body=true /\
forallb curve_check curve_helpers=true /\
excludes_site ev_store curve_allowed curve_body=true /\forallb(excluded_entry ev_store curve_allowed)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition curve_products {F}(en:state 64 F) addr:=forall p s xs b ls rt,
reached curve_body en p s ->calls_here p(strlit "u256_mulmod")xs ->Qz7e.entry_call s(strlit "u256_mulmod")xs b ls rt ->
table_writes_separate b(set_locals ls(dec_clock s))addr.
Local Opaque fcheck guest_table guestAst.
Theorem curve_writes_above {F}(en:state 64 F) out addr:code en=guest_table ->
has_word en(strlit "out")out ->w2n out+64<=scratchStart ->scratchStart<=w2n addr ->
(forall y sh xs tl s,reached curve_body en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
curve_products en addr ->table_writes_separate curve_body en addr.
Proof.
intros C O Room High Alloc Mul;destruct curve_rooms_checked as(Root & All & Ex & Cl).
apply(checked_helper_writes curve_boundary curve_req curve_spec in_curve curve_body en [(strlit "out",64)] addr C Root).
- intros f Good. unfold in_curve in Good. apply existsb_exists in Good as(k & K & Eq). apply bool_decide_spec in Eq;subst k. exact((proj1(forallb_forall curve_check curve_helpers))All f K).
- intros x c p[Eq|[]]V;injection Eq as <- <-;unfold has_word in O;rewrite O in V;injection V as <-;exact Room.
- exact Alloc.
- intros de dv u At;pose proof(excluded_reach ev_store curve_allowed Cl _ _ _ _ C Ex At)as No;cbn[ev_store]in No;destruct(ev_offset de);[discriminate No|reflexivity].
- intros b0 u p s f xs b ls rt A Here W Enter (rs & Req & Ranges).
pose proof(act_reached _ _ _ _ _ _ _ A)as At;pose proof(path_code _ _ C _ _ At)as Cs.
apply orb_true_iff in W as[W|W];apply bool_decide_spec in W;subst f;[exact(Mul p s xs b ls rt At Here Enter)|].
destruct xs as[|a[|d[|extra tl]]];cbn[curve_req wreq1]in Req;try discriminate Req.
injection Req as <-.
assert(Fn:FLOOKUP guest_table(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(function_body guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument s _ _ b ls rt _ _ _ 1%nat _ _ Cs Enter Fn eq_refl eq_refl)as(w & _ & Ew & _).
exact(u256_to_be32_writes s _ b ls rt addr Cs Enter d w eq_refl Ew(Ranges d 32 w(or_introl eq_refl)Ew) High).
- exact High.
Qed.
End Qz1df6.

Module Qz1df7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz117c Qz5 Qz3 Qz7e Qz19d Qz31f Qz1a3 Qz4b Qz2b7 Qz2ff Qz17 Qz1d Qz16e4 Qz1c84 Qz5e4 Qz100d Qz1680 Qz1a2 Qz1c8d Qz1c8a Qz1c8e Qz162 Qz46 Qz101c Qz1247 Qz1 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import lemmas.
Import extra.
Import Qz1c81 Qz1c80 Qzfb8 Qz100e Qz3b6 Qz16b1 Qz17 Qz1686 Qze5 Qz16e1 Qz168c Qz1c91 Qz1c7b Qz3e Qz4d Qz316 Qz13a5 Qz101c Qz63.
Definition no_byte p:=match p:prog 64 with StoreByte _ _=>false|_=>true end.
Lemma no_lex_byte {F}(en u:state 64 F)root de dv:lreach root en(StoreByte de dv)u ->forallb no_byte(subs root)=true ->False.
Proof. intros L Check;pose proof((proj1(forallb_forall _ _))Check _ (lreach_sub _ _ _ _ L))as Bad;discriminate Bad. Qed.
Ltac byte_next P L:=
let P' :=fresh "P" in let L':=fresh "L" in
lazymatch type of L with
|lreach(DecCall _ _ _ _ _) _ _ _=>destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(? & ? & ? & ? & ? & _ & _ & _ & P' & L')];[discriminate Bad|]
|lreach(Dec _ _ _ _) _ _ _=>destruct(tdecl _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(? & _ & P' & L')];[discriminate Bad|]
|lreach(Seq _ _) _ _ _=>destruct(tseq _ _ _ _ _ _ _ P L)as[[Bad _]|[Left|(? & _ & P' & L')]];
[discriminate Bad|exfalso;exact(no_lex_byte _ _ _ _ _ Left eq_refl)|]
end;clear P L;rename P' into P;rename L' into L.
Lemma list_header_value {F}(s z:state 64 F) xs b ls rt val:code s=guest_table ->
Qz7e.entry_call s(strlit "rlp_list_header_len")xs b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->
exists n,1<=n<=9 /\val=ValWord(n2w n).
Proof.
intros C E Run;pose proof(Qz1680.entry_sok s _ xs b ls rt C E)as Sh.
destruct(Sh(strlit "payload_len")One ltac:(vm_compute;reflexivity))as(v & Lv & Sv).
destruct(shape_word _ Sv)as[len ->].
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
pose proof E as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(list_length_range (set_locals ls(dec_clock s)) z len val C Lv Run).
Qed.
Theorem initialized_authority_byte input ctxt s0 k en u de dv dst addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start ra_body en ->lreach ra_body en(StoreByte de dv)u ->
eval u de=Some(ValWord dst) ->scratchStart<=w2n addr ->addr<>byte_align dst.
Proof.
intros D start Origin L Dest High.
assert(C:code en=guest_table)by exact(path_code _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin).
pose proof(lreach_sub _ _ _ _ L)as Full.
pose proof(Qz100d.lr0 ra_body en)as P.
unfold ra_body,function_body in L;cbn[guestFn_recover_authority body]in L.
match type of L with lreach ?bd _ _ _=>change(lreach ra_body en bd en)in P end.
do 11 byte_next P L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(b & ls & rt & val & z & Entry & Alloc & Sh & Got & Tail)];[discriminate Bad|].
lazymatch type of P with lreach _ _ _ ?st=>set(pre:=st)in * end.
pose proof(lreach_code _ _ _ _ C P)as Cp.
destruct(initialized_allocation_room input ctxt s0 k _ _ _ _ pre D(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ P)))
as(hp & Ptr & Low & Ceiling & Al).
destruct(entry_locals pre _ _ b ls rt _ _ _ [ValWord(n2w 128)] Cp alloc_lookup_fields Entry eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(heap_alloc_return st z(n2w 128)val Cp eq_refl Alloc)
as(base & Hp & Room & Limit & -> & _)end.
change(heap_ptr_at pre base)in Hp;unfold heap_ptr_at in Ptr,Hp;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Ceiling);change(w2n(n2w 128:word 64))with 128 in Room.
set(sbuf:=set_var(strlit "buf")_ _)in Got,Tail.
assert(Buf:has_word sbuf(strlit "buf")hp)by(unfold has_word;apply setv_here).
clear P L;rename Tail into L.
lazymatch type of L with lreach ?rest _ _ _=>pose proof(Qz100d.lr0 rest sbuf)as P end.
repeat lazymatch type of L with
|lreach(DecCall _ _ (strlit "rlp_list_header_len") _ _) _ _ _=>fail
|_=>byte_next P L end.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(hd & env & sh & v & last & E & Run & _ & Ph & Lh)];[discriminate Bad|].
lazymatch type of P with lreach _ _ _ ?st=>set(prior:=st)in * end.
assert(B:has_word prior(strlit "buf")hp)by(unfold has_word;lazymatch type of P with lreach ?root ?e _ _=>rewrite(lreach_lkeep (strlit "buf")root e _ _ eq_refl P)end;exact Buf).
pose proof(lreach_code _ _ _ _ (lreach_code _ _ _ _ C Got) P)as Ch.
destruct(list_header_value prior last _ hd env sh v Ch E Run)as(n & Bound & ->).
set(after:=set_var(strlit "hl")_ _)in Ph,Lh.
destruct(tdecl _ _ _ _ _ _ _ _ _ Ph Lh)as[[Bad _]|(ptr & Eval & Ps & Rest)];[discriminate Bad|].
assert(Hb:has_word after(strlit "buf")hp)by(unfold has_word,after;rewrite cont_key by discriminate;exact B).
assert(Hn:has_word after(strlit "hl")(n2w n))by(unfold has_word;apply setv_here).
cbn[eval extra.OPT_MMAP]in Eval;rewrite Hb,Hn in Eval;cbn in Eval;injection Eval as <-.
lazymatch type of Rest with lreach _ ?st _ _=>set(at_start:=st)in * end.
lazymatch type of Rest with lreach ?root ?e _ _=>pose proof(lreach_lkeep(strlit "start")root e _ _ eq_refl Rest)as Keep end.
assert(I:In(StoreByte de dv)(filter(fun p=>negb(no_byte p))(subs ra_body)))by(apply filter_In;split;[exact Full|reflexivity]).
change(In(StoreByte de dv)[StoreByte(Op Galette.cakeml.compiler.encoders.asm.asm.Sub[Var Local(strlit "start");Const(n2w 1)])(Const(n2w 5))])in I.
destruct I as[Eq|[]];injection Eq as <- <-.
cbn[eval extra.OPT_MMAP]in Dest;rewrite Keep in Dest;unfold at_start in Dest;rewrite setv_here in Dest;cbn in Dest;injection Dest as <-.

intro Eq;subst addr.
match type of High with _<=w2n(byte_align ?x)=>pose proof(byte_align_le x)as Align end.
change(w2n heap_limit)with scratchStart in Limit.
change(dimword 64)with 18446744073709551616 in *.
change scratchStart with 2952790016 in *.
assert(Nval:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Add:w2n(hp+n2w 10)%w=w2n hp+10)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n(hp+n2w 10-n2w n)%w=w2n hp+10-n)by(rewrite sub_word by(rewrite Add,Nval;lia);rewrite Add,Nval;reflexivity).
assert(Bv:w2n(hp+n2w 10-n2w n-n2w 1)%w=w2n hp+10-n-1).
{ rewrite sub_word by(change(w2n(n2w 1:word 64))with 1;lia);rewrite A;reflexivity. }
replace (n2w 10+n2w 0:word 64)%w with(n2w 10:word 64)in Align,High by reflexivity.
rewrite Bv in Align;lia.
Qed.
End Qz1df7.

Module Qz1df8.
Import alist.
Import Qz1242 Qz196.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz195 Qz1 Qz5 Qz3 Qz3b5 Qz3b1 Qz3b0 Qz3ac Qz3ab Qz60 Qz101c Qz100e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma cursor_and_buffer {F} (s z t:state 64 F) buf p k:
has_word s(strlit "buf")buf ->has_word s(strlit "p")p ->
evaluate(cursor_advance,set_var(strlit "w")(ValWord(n2w k))(set_locals(locals s)z))=(None,t) ->
has_word t(strlit "buf")buf /\has_word t(strlit "p")(p+n2w k)%w.
Proof.
intros B P A;split;[|exact(proj1(advance_by_width s z t p k P A))].
destruct(assignment_state _ _ _ _ A)as(v & _ & ->).
unfold has_word;rewrite setv_other,cont_key by discriminate;exact B.
Qed.

Lemma address_cursor {F} (s u t:state 64 F) buf p src:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "p")p ->
w2n p+56<=dimword 64 ->
evaluate(width_call(strlit "rlp_encode_bytes")[loc "p";src;panLang.Const(n2w 20)],s)=(None,u) ->
evaluate(cursor_advance,u)=(None,t) ->
exists k,1<=k<=21 /\has_word t(strlit "buf")buf /\has_word t(strlit "p")(p+n2w k)%w.
Proof.
intros C B P Fit E A.
destruct(width_call_result _ _ _ _ E)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[sv|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:has_word entry(strlit "n")(n2w 20))by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_bytes_output entry z p (n2w 20) val C D N ltac:(change(20<=55);lia) Fit Run)as(k & Bound & -> & _).
exists k;split;[exact Bound|eapply cursor_and_buffer;eassumption].
Qed.

Lemma nonce_cursor {F} (s u t:state 64 F) buf p src:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "p")p ->
w2n p+9<=dimword 64 ->
evaluate(width_call(strlit "rlp_encode_word")[loc "p";src],s)=(None,u) ->
evaluate(cursor_advance,u)=(None,t) ->
exists k,1<=k<=9 /\has_word t(strlit "buf")buf /\has_word t(strlit "p")(p+n2w k)%w.
Proof.
intros C B P Fit E A.
destruct(width_call_result _ _ _ _ E)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[sv|]in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(word_encoder,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool eqn:Acc in Look;[injection Look as <- <- <-|discriminate Look].
apply andb_true_iff in Acc as(_ & Rel);apply bool_decide_spec in Rel.
assert(Sh:shape_of sv=One)by(exact(eq_sym(rel_nth _ _ 1%nat _ _ Rel eq_refl eq_refl))).
destruct(shaped_one _ Sh)as(w & ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:has_word entry(strlit "dst")p)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:has_word entry(strlit "w")w)by(unfold entry,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(rlp_word_output_range entry z p w val C D W Fit Run)as(k & Bound & -> & _).
exists k;split;[exact Bound|eapply cursor_and_buffer;eassumption].
Qed.
End Qz1df8.

Module Qz1df9.

Import lemmas.
Import extra.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1df7 Qz1c80 Qz31f Qz1c81 Qz1df8 Qz100d Qz101c Qz195 Qz3b5 Qz3b1 Qz1 Qzfb8 Qz46 Qz16e1 Qz100e Qz5 Qz3 Qz2ff Qz17 Qz168c Qz16b1 Qz1c7b.
Import finite_map.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Ltac next_hash_seq P R Here result :=
let Left:=fresh "Left" in let P':=fresh "P" in let R':=fresh "R" in
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Left|(? & result & P' & R')]];
[notsite Here|exfalso;pose proof(allcalls_reach _ _ _ _ _ _ Left Here)as Impossible;exact Impossible|];
clear P R;rename P' into P;rename R' into R.

Theorem hash_payload_fields {F}(en u:state 64 F) q args:
code en=guest_table ->
(forall y sh xs tl s,lreach ra_body en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach ra_body en q u ->calls_here q(strlit "keccak256")args ->
(exists payload,has_word u(strlit "payload")payload /\w2n payload<=63) /\
(exists h,has_word u(strlit "hl")(n2w h) /\1<=h<=9).
Proof.
intros C HA R Here.
pose proof(Qz100d.lr0 ra_body en)as P.
unfold ra_body,function_body in R;cbn[guestFn_recover_authority body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach ra_body en bd en)in P end.
do 14 adv P R Here.
next_hash_seq P R Here Init.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Bytes.
destruct(ra_rlp_cursor en _ _ _ C HA Bytes(conj eq_refl eq_refl))as(_ & buf & p & off & B & Pc & Fit & Offset & Small).
pose proof(lreach_code _ _ _ _ C P)as Cb.
next_hash_seq P R Here CallB.
next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit.
destruct(address_cursor _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia) CallB AdvB)as(k & K & B1 & P1).
pose proof(lreach_code _ _ _ _ C P)as Cw.
next_hash_seq P R Here CallW.
next_hash_seq P R Here AdvW.
assert(S1:w2n(p+n2w k)%w=w2n p+k)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(nonce_cursor _ _ _ buf _ _ Cw B1 P1 ltac:(change(dimword 64)with 18446744073709551616;lia) CallW AdvW)as(j & J & B2 & P2).
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(-> & _)|(payloadv & V & PP & RR)];[notsite Here|].
destruct(sub_inputs _ _ _ _ V)as(p2 & b10 & Ep & Eb & ->).
destruct(add_inputs _ _ _ _ Eb)as(bufv & ten & Ebuf & Eten & Sum);injection Sum as ->.
cbn[eval]in Ep,Ebuf,Eten;rewrite P2 in Ep;rewrite B2 in Ebuf;injection Ep as <-;injection Ebuf as <-;injection Eten as <-.
split.
2:{ destruct(tdec _ _ _ _ _ _ _ _ _ _ PP RR)as[(-> & _)|(hdr & hls & hrt & hv & hz & He & Hr & _ & HP & HR)];[notsite Here|].
destruct(list_header_value _ hz _ hdr hls hrt hv (lreach_code _ _ _ _ C PP) He Hr)as(h & Bound & ->).
exists h;split;[|exact Bound]. unfold has_word.
lazymatch type of HR with lreach ?root ?s _ _=>rewrite(lreach_lkeep(strlit "hl")root s _ _ eq_refl HR)end;apply cont_here. }
eexists;split.
- unfold has_word;lazymatch type of RR with lreach ?root ?s _ _=>rewrite(lreach_lkeep(strlit "payload")root s _ _ eq_refl RR)end;apply setv_here.
- assert(S2:w2n(p+n2w k+n2w j)%w=w2n(p+n2w k)%w+j)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(B10:w2n(buf+n2w 10)%w=w2n buf+10)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
rewrite sub_word by lia;lia.
Qed.

Theorem authority_hash_length {F}(en u:state 64 F) q args a n out:
code en=guest_table ->
(forall y sh xs tl s,lreach ra_body en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->
lreach ra_body en q u ->calls_here q(strlit "keccak256")args ->
extra.OPT_MMAP(eval u)args=Some[ValWord a;ValWord n;ValWord out] ->w2n n<=73.
Proof.
intros C HA R Here Av.
destruct(hash_payload_fields en u q args C HA R Here)as[(pay & Pay & S) (h & Hl & H)].
pose proof(allcalls_reach _ _ _ _ _ _ R Here)as I.
change(In args [[Op asm.Sub[loc "start";panLang.Const(n2w 1)];
Op asm.Add[loc "payload";loc "hl";panLang.Const(n2w 1)];loc "h"];
[loc "pt";panLang.Const(n2w 64);loc "h"]])in I.
destruct I as[<-|[<-|[]]];destruct(mmap3 _ _ _ _ _ _ _ Av)as(_ & Len & _).
- cbn[eval loc extra.OPT_MMAP]in Len;rewrite Pay,Hl in Len;injection Len as <-.
change(w2n(pay+(n2w h+(n2w 1+n2w 0)))%w<=73).
rewrite(proj1 WORD_ADD_0).
assert(B:w2n(n2w h:word 64)=h)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,frame_slot_offset;change(dimword 64)with 18446744073709551616 in *;
rewrite ?frame_slot_offset,?B;try lia;change(dimword 64)with 18446744073709551616;lia.
- cbn[eval]in Len;injection Len as <-;vm_compute;discriminate.
Qed.
End Qz1df9.

Module Qz1dfa.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1df9 Qz1df7 Qz1df8 Qz1c81 Qz1c80 Qz31f Qz100d Qz101c Qz1 Qzfb8 Qz46 Qz16e1 Qz100e Qz5 Qz3 Qz16b1 Qz1c7b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition alloc_ceiling {F}(en:state 64 F):=forall y sh xs tl s,
lreach ra_body en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.

Ltac to_address C HA R Here P buf p off B Pc Fit Offset OffBound :=
lazymatch type of R with lreach ra_body ?en _ _=>pose proof(Qz100d.lr0 ra_body en)as P end;
unfold ra_body,function_body in R;cbn[guestFn_recover_authority body]in R;
lazymatch type of R with lreach ?bd ?en _ _=>change(lreach ra_body en bd en)in P end;
do 14 adv P R Here;
let Init:=fresh in next_hash_seq P R Here Init;
let Bytes:=fresh in pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Bytes;
destruct(ra_rlp_cursor _ _ _ _ C HA Bytes(conj eq_refl eq_refl))as(_ & buf & p & off & B & Pc & Fit & Offset & Small).

Theorem nonce_destination {F}(en st:state 64 F) q xs dst nonce:
code en=guest_table ->alloc_ceiling en ->lreach ra_body en q st ->calls_here q(strlit "rlp_encode_word")xs ->
OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord nonce] ->w2n dst+9<=scratchStart.
Proof.
intros C HA R Here Av;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
pose proof(lreach_code _ _ _ _ C P)as Cb;next_hash_seq P R Here CallB;next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit|-*.
destruct(address_cursor _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia) CallB AdvB)as(k & K & _ & P1).
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> & _)|[Left|(after_run & _ & _ & Right)]];[notsite Here| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply lreach_plain2 in Left;destruct Left as(-> & ->);destruct Here as[_ <-].
cbn[OPT_MMAP]in Av;lazymatch type of P1 with has_word ?s0 _ _=>change(eval s0(Var Local(strlit "p"))=Some(ValWord(p+n2w k)%w))in P1 end;rewrite P1 in Av;
destruct(eval _ _)in Av;[injection Av as <- _|discriminate Av].
rewrite frame_slot_offset;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem header_destination {F}(en st:state 64 F) q xs dst payload:
code en=guest_table ->alloc_ceiling en ->lreach ra_body en q st ->calls_here q(strlit "rlp_encode_list_header")xs ->
OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord payload] ->w2n dst+9<=scratchStart.
Proof.
intros C HA R Here Av;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
lazymatch type of R with lreach ?root ?e _ _=>pose proof(Qz100d.lr0 root e)as Loc end.
do 4 (let I:=fresh in next_hash_seq Loc R Here I).
destruct(tdecl _ _ _ _ _ _ _ _ _ Loc R)as[(-> & _)|(pay & _ & Pp & Rp)];[notsite Here|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pp Rp)as[(-> & _)|(hd & env & sh & hv & hz & Entry & Run & _ & Ph & Rh)];[notsite Here|].
destruct(list_header_value _ hz _ hd env sh hv (lreach_code _ _ _ _ (lreach_code _ _ _ _ C P) Pp) Entry Run)as(h & Bound & ->).
destruct(tdecl _ _ _ _ _ _ _ _ _ Ph Rh)as[(-> & _)|(ptr & Value & Ps & Rest)];[notsite Here|].
lazymatch type of Ph with lreach ?root ?e _ ?prior=>assert(Bh:has_word prior(strlit "buf")buf)
by(unfold has_word;rewrite(lreach_lkeep(strlit "buf")root e _ _ eq_refl Ph);exact B)end.
destruct(sub_inputs _ _ _ _ Value)as(b10 & hword & E10 & Eh & ->).
destruct(add_inputs _ _ _ _ E10)as(bv & ten & Eb & Et & Sum);injection Sum as ->.
cbn[eval]in Eb,Et,Eh;rewrite Bh in Eb;rewrite cont_here in Eh;injection Eb as <-;injection Et as <-;injection Eh as <-.
destruct(tseq _ _ _ _ _ _ _ Ps Rest)as[(-> & _)|[Left|(after_run & _ & _ & Right)]];[notsite Here| |].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply lreach_plain2 in Left;destruct Left as(-> & ->);destruct Here as[_ <-].
cbn[OPT_MMAP eval]in Av;rewrite setv_here in Av;destruct(FLOOKUP _ _)in Av;[injection Av as <- _|discriminate Av].
change scratchStart with 2952790016 in Fit|-*.
assert(HeaderWidth:w2n(n2w h:word 64)=h)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(BufferOffset:w2n(buf+n2w 10)%w=w2n buf+10)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
rewrite sub_word by lia;lia.
Qed.
End Qz1dfa.

Module Qz1dfb.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1df5 Qz1df6 Qz1df9 Qz1dfa Qz1d Qz117c Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz31f Qz4b Qz100d Qz1c81 Qz1c80 Qz100e Qz101c Qz1 Qzee6 Qz1250 Qz2b7 Qz63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Theorem recovery_point_output {F}(en st:state 64 F) q xs b ls rt:
code en=guest_table ->alloc_ceiling en ->lreach ra_body en q st ->
calls_here q(strlit "secp256k1_recover")xs ->Qz7e.entry_call st(strlit "secp256k1_recover")xs b ls rt ->
b=curve_body /\exists out,has_word(set_locals ls(dec_clock st))(strlit "out")out /\w2n out+64<=scratchStart.
Proof.
intros C HA R Here Entry;pose proof(lreach_code _ _ _ _ C R)as Cs.
pose proof(Qz100d.lr0 ra_body en)as P.
unfold ra_body,function_body in R;cbn[guestFn_recover_authority body]in R.
lazymatch type of R with lreach ?bd _ _ _=>change(lreach ra_body en bd en)in P end.
repeat lazymatch type of R with
|lreach(DecCall(strlit "pt") _ _ _ _) _ _ _=>fail
|lreach(Seq _ _) _ _ _=>let E:=fresh in next_hash_seq P R Here E
|_=>adv P R Here end.
destruct(HA _ _ _ _ _ P)as(hp & Ptr & Ceiling).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> & _)|(ba & la & ra & av & az & Ea & Alloc & _ & P1 & R1)];[notsite Here|].
pose proof(lreach_code _ _ _ _ C P)as Ca.
destruct(entry_locals _ _ _ ba la ra _ _ _ [ValWord(n2w 64)] Ca alloc_lookup_fields Ea eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?s0)=_=>destruct(heap_alloc_return s0 az (n2w 64) av Ca
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Alloc)as(base & Hp & Room & Limit & -> & _)end.
change(w2n heap_limit)with scratchStart in Room,Limit;
lazymatch type of Ptr with ?p=Some _=>change(p=Some(ValWord base))in Hp end;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Ceiling);change(w2n(n2w 64:word 64))with 64 in Room.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P1 R1)as[(-> & ->)|(bb & lb & rb & vb & zb & _ & _ & _ & _ & Rest)].
2:{ pose proof(allcalls_reach _ _ _ _ _ _ Rest Here)as Bad;exact(False_ind _ Bad). }
destruct Here as[_ <-].
assert(Fn:FLOOKUP guest_table(strlit "secp256k1_recover")=Some([(strlit "msg_hash",One);(strlit "r",Comb[One;One;One;One]);(strlit "s",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(curve_body,One)))by(vm_compute;reflexivity).
destruct(checked_scalar_call_argument _ _ _ b ls rt _ _ _ 4%nat _ _ Cs Entry Fn eq_refl eq_refl)as(out & -> & E & Out).
cbn[eval]in E;rewrite cont_here in E;injection E as <-;split;[reflexivity|exists hp;split;[exact Out|lia]].
Qed.
Theorem initialized_curve_writes input ctxt s0 k en st p xs b ls rt addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start ra_body en ->code en=guest_table ->alloc_ceiling en ->
lreach ra_body en p st ->calls_here p(strlit "secp256k1_recover")xs ->
Qz7e.entry_call st(strlit "secp256k1_recover")xs b ls rt ->
scratchStart<=w2n addr ->table_writes_separate b(set_locals ls(dec_clock st))addr.
Proof.
intros D start Origin C HA Lex Here Entry High.
destruct(recovery_point_output en st p xs b ls rt C HA Lex Here Entry)as(-> & out & O & Room).
refine(curve_writes_above _ out addr _ O Room High _ _).
- exact(lreach_code _ _ _ _ C Lex).
- intros y sh args tl u Alloc.
pose proof(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ Lex))as At.
pose proof(call_lift _ _ _ _ _ _ _ _ _ At Here Entry _ _ Alloc)as Site.
destruct(initialized_allocation_room input ctxt s0 k _ _ _ _ u D Site)as(hp & Ptr & _ & Low & _);exists hp;auto.
- intros mp ms mx mb ml mr Within Call Enter.
pose proof(reached_trans _ _ _ _ _ _ Origin(lreach_reached _ _ _ _ Lex))as At.
exact(initialized_product_writes input ctxt s0 k mp ms mx mb ml mr addr D
(call_lift _ _ _ _ _ _ _ _ _ At Here Entry _ _ Within) Call Enter High).
Qed.
End Qz1dfb.

Module Qz1dfc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import Qz1a2 Qz195 Qz3af Qz5 Qz3 Qz1 Qz1c84 Qz5e4 Qz2b7 Qz1247 Qz1c80 Qz1c81 Qz100d Qz1684 Qz16e1 Qz31f Qz7e Qz101c Qz100e Qzfb8 Qz17 Qz1c8a.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma scalar_store {F}(en st:state 64 F) out de dv d:
code en=guest_table ->has_word en(strlit "out")out ->lreach scalar_bytes en(StoreByte de dv)st ->
eval st de=Some(ValWord d) ->w2n out+32<=dimword 64 ->w2n d<w2n out+32.
Proof.
intros C O L Dest Fit.
assert(Os:has_word st(strlit "out")out)by(unfold has_word;rewrite(lreach_lkeep(strlit "out")scalar_bytes en _ _ eq_refl L);exact O).
pose proof(Qz100d.lr0 scalar_bytes en)as P.
unfold scalar_bytes,function_body in L;cbn[guestFn_u256_to_be_min body]in L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(b & ls & rt & val & z & Entry & Run & _ & P1 & R1)];[discriminate Bad|].
assert(Fn:FLOOKUP guest_table(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(function_body guestFn_u256_byte_length,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(u256_byte_length_bound (set_locals ls(dec_clock en)) z val C Run)as(n & -> & Small).
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[[Bad _]|(i0 & _ & P2 & R2)];[discriminate Bad|].
destruct(tseq _ _ _ _ _ _ _ P2 R2)as[[Bad _]|[Left|(w & _ & _ & Right)]];[discriminate Bad| |].
2:{ pose proof(Qz1247.lreach_sub _ _ _ _ Right)as[Bad|[]];discriminate Bad. }
destruct(lreach_while_inv _ _ _ _ _ Left)as(head & Wi & [[Bad _]|(g & G & Nz & _ & Body)]);[discriminate Bad|].
assert(Ln:has_word head(strlit "len")n).
{ unfold has_word;rewrite(witer_keeps _ scalar_iteration _ _ (strlit "len") eq_refl Wi);rewrite setv_other by discriminate;apply cont_here. }
cbn[eval]in G;rewrite Ln in G;destruct(FLOOKUP(locals head)(strlit "i"))as[[[idx]| |]|]eqn:I in G;try discriminate G.
injection G as <-;cbn[asm.word_cmp]in Nz;destruct(word_lo idx n)eqn:Less;[|contradiction Nz;reflexivity].
apply WORD_LO in Less.
lazymatch type of Body with lreach ?p ?s _ _=>pose proof(Qz100d.lr0 p s)as B end.
destruct(tdecl _ _ _ _ _ _ _ _ _ B Body)as[[Bad _]|(pos & _ & B1 & L1)];[discriminate Bad|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ B1 L1)as[[Bad _]|(hd & env & sh & v & last & _ & _ & _ & B2 & L2)];[discriminate Bad|].
destruct(tseq _ _ _ _ _ _ _ B2 L2)as[[Bad _]|[Leaf|(s3 & _ & _ & Right)]];[discriminate Bad| |].
2:{ pose proof(Qz1247.lreach_sub _ _ _ _ Right)as[Bad|[]];discriminate Bad. }
destruct(lreach_first _ _ _ _ Leaf)as[(Eq & ->)|(p & s & Edge & _)];[injection Eq as -> ->|inversion Edge].
destruct(add_inputs _ _ _ _ Dest)as(a & j & Ea & Ej & Sum);injection Sum as ->.
cbn[eval]in Ea,Ej;rewrite Os in Ea;injection Ea as <-;rewrite cont_key,setv_other in Ej by discriminate;
change(FLOOKUP(locals head)(strlit "i")=Some(ValWord j))in Ej;rewrite I in Ej;injection Ej as <-.
rewrite wadd;lia.
Qed.
Theorem scalar_writes {F}(en:state 64 F) out addr:
code en=guest_table ->has_word en(strlit "out")out ->w2n out+32<=w2n addr ->table_writes_separate scalar_bytes en addr.
Proof.
intros C O After;apply writes_safe_separate;intros q st Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & s & f & xs & b & ls & rt & Lex & Here & Entry & Path)].
- destruct q;try exact Logic.I.
+ assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs scalar_bytes)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _ (Qz1247.lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
+ intros d Dest;pose proof(scalar_store en st out _ _ d C O L Dest ltac:(pose proof(w2n_lt addr);lia)).
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n d/8*8)in Eq;lia.
- assert(Check:forallb(checked_writer_sites(fun _=>false)(fun _ _=>true) 5 p)(callees scalar_bytes)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check f(calls_callees _ _ _ _ (Qz1247.lreach_sub _ _ _ _ Lex)Here))as Read.
pose proof(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) scalar_bytes en addr C ltac:(intros;discriminate)
5 p s f xs b ls rt(lreach_reached _ _ _ _ Lex)Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End Qz1dfc.

Module Qz1dfd.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.

Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz3b0 Qz5e4 Qz1b Qz46 Qz2b7 Qz7e.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma short_header_writes {F}(en:state 64 F) dst len addr:
has_word en(strlit "dst")dst ->has_word en(strlit "n")len ->w2n len<=55 ->
w2n dst<w2n addr ->all_writes_safe addr(function_body guestFn_rlp_write_header)en.
Proof.
intros D Len Small After.
unfold function_body;cbn[guestFn_rlp_write_header body];apply safe_write_seq.
- apply safe_write_if.
+ apply safe_write_seq.
* apply safe_simple_write;[|intros q t Step;inversion Step].
intros actual Dest;cbn[eval]in Dest;rewrite D in Dest;injection Dest as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;
change(w2n addr=w2n dst/8*8)in Eq;lia.
* intros;apply safe_simple_write;[exact Logic.I|intros q t Step;inversion Step].
+ apply safe_simple_write;[exact Logic.I|intros q t Step;inversion Step].
- intros u E;exfalso.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Len in E;
cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 55:word 64))with 55 in E.
assert(No:(55 <? w2n len)=false)by(apply N.ltb_ge;lia);rewrite No in E;cbn[negb]in E.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(seq_done _ _ _ _ E)as(z & _ & Ret);rewrite evaluate_eqn in Ret;discriminate Ret.
Qed.
End Qz1dfd.

Module Qz1dfe.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1247 Qz195 Qz3b0 Qz1dfd Qz5 Qz3 Qz1 Qz7e Qz31f Qz100d Qz101c Qzfb8 Qz1c80 Qz100e Qz46 Qz1c7b Qz2b7 Qz5e4 Qz5e5 Qz1c84 Qz168c.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Lemma bytes_header_entry {F}(s:state 64 F) dst len b ls rt:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "n")len ->
entry_call s(strlit "rlp_write_header")[loc "dst";panLang.Const(n2w 128);loc "n"] b ls rt ->
b=function_body guestFn_rlp_write_header /\has_word(set_locals ls(dec_clock s))(strlit "dst")dst /\
has_word(set_locals ls(dec_clock s))(strlit "n")len.
Proof.
intros C D N Entry.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
destruct(entry_locals s _ _ b ls rt _ _ _ [ValWord dst;ValWord(n2w 128);ValWord len] C Fn Entry
ltac:(cbn[OPT_MMAP eval loc];rewrite D,N;reflexivity))as(-> & ->).
split;[reflexivity|split];unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Theorem short_bytes_writes {F}(en:state 64 F) dst len addr:
code en=guest_table ->has_word en(strlit "dst")dst ->has_word en(strlit "n")len ->
w2n len<=55 ->w2n dst+1+w2n len<=w2n addr ->table_writes_separate encode_bytes en addr.
Proof.
intros C D N Small Room.
assert(Keep:forall p s,lreach encode_bytes en p s ->
has_word s(strlit "dst")dst /\has_word s(strlit "n")len).
{ intros p s R;split;unfold has_word;[rewrite(lreach_lkeep(strlit "dst")encode_bytes en p s eq_refl R);exact D|
rewrite(lreach_lkeep(strlit "n")encode_bytes en p s eq_refl R);exact N]. }
apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & s & f & xs & b & ls & rt & Lex & Here & Entry & Path)].
- pose proof(lreach_sub _ _ _ _ L)as Sub;destruct q;try exact Logic.I.
+ assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs encode_bytes)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _ Sub)as Bad;discriminate Bad.
+ assert(I:In(StoreByte e e0)(filter(fun x=>match x with StoreByte _ _=>true|_=>false end)(subs encode_bytes)))
by(apply filter_In;auto).
change(In(StoreByte e e0)[StoreByte(loc "dst")(loc "b")])in I;destruct I as[Eq|[]];injection Eq as <- <-.
intros d E;cbn[eval loc]in E;rewrite(proj1(Keep _ _ L))in E;injection E as <-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n dst/8*8)in Eq;lia.
- pose proof(Qz100d.lr0 encode_bytes en)as P.
unfold encode_bytes,function_body in Lex;cbn[guestFn_rlp_encode_bytes body]in Lex.
destruct(tseq _ _ _ _ _ _ _ P Lex)as[(-> & _)|[Left|(m & _ & Pm & Rm)]];[notsite Here| |].
{ pose proof(calls_callees _ _ _ _ (lreach_sub _ _ _ _ Left)Here)as Bad;exact(False_ind _ Bad). }
destruct(Keep _ _ Pm)as(Dm & Nm);pose proof(lreach_code _ _ _ _ C Pm)as Cm.
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pm Rm)as[(-> & ->)|(hd & env & sh & v & z & He & Run & _ & Pb & Rb)].
+ destruct Here as[<- <-];destruct(bytes_header_entry m dst len b ls rt Cm Dm Nm Entry)as(-> & Db & Nb).
exact(short_header_writes _ dst len addr Db Nb Small ltac:(lia) _ _ Path).
+ destruct(bytes_header_entry m dst len hd env sh Cm Dm Nm He)as(-> & Dh & Nh).
destruct(short_header_output _ z dst len v Dh Nh Small Run)as(-> & _).
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> & _)|[Left|(w & _ & _ & Right)]];[notsite Here| |].
2:{ pose proof(calls_callees _ _ _ _ (lreach_sub _ _ _ _ Right)Here)as Bad;exact(False_ind _ Bad). }
apply lreach_plain2 in Left;destruct Left as(-> & ->);destruct Here as[<- <-].
pose proof Entry as(vs & Av & _).
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))by(vm_compute;reflexivity).
destruct(Qz1c7b.entry3 _ _ _ _ _ _ _ vs b ls rt (lreach_code _ _ _ _ C Pb) Fn Av Entry)as(d & src & n & -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ad & _ & An).
destruct(add_inputs _ _ _ _ Ad)as(a & h & Ea & Eh & Sum);injection Sum as ->.
cbn[eval]in Ea,Eh,An;rewrite cont_key in Ea,An by discriminate;rewrite Dm in Ea;rewrite Nm in An;rewrite cont_here in Eh;injection Ea as <-;injection An as <-;injection Eh as <-.
lazymatch type of Path with reached _ ?s0 _ _=>set(copy:=s0)in * end.
assert(Dc:has_word copy(strlit "dst")(dst+n2w 1)%w)by(unfold copy,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nc:has_word copy(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;unfold copy,has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(w2n_lt addr)as Limit.
pose proof(memcpy_reached_writes copy _ (w2n len) addr Dc Nc ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(rewrite frame_slot_offset by lia;lia))as S.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End Qz1dfe.

Module Qz1dff.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qz1c81 Qz1dfc Qz1dfe Qz3b0 Qz3af Qz1250 Qz195 Qz5 Qz3 Qz1 Qz1c84 Qz5e4 Qz2b7 Qz1247 Qz1c80 Qz100d Qz31f Qz7e Qz101c Qz100e Qz4b Qz63 Qz1a2 Qz1c8a Qz1c7b.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition put_body:=function_body guestFn_rlp_put_u256.
Definition put_allocations {F}(en:state 64 F):=forall y sh xs tl s,lreach put_body en(DecCall y sh(strlit "alloc")xs tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma put_children {F}(en st:state 64 F) dst addr q f xs b ls rt:
code en=guest_table ->has_word en(strlit "dst")dst ->w2n dst+41<=scratchStart ->scratchStart<=w2n addr ->
put_allocations en ->lreach put_body en q st ->calls_here q f xs ->Qz7e.entry_call st f xs b ls rt ->
(f=strlit "u256_to_be_min" \/f=strlit "rlp_encode_bytes") -> table_writes_separate b(set_locals ls(dec_clock st))addr.
Proof.
intros C D Fit High HA L Here Enter Kind.
pose proof(lreach_code _ _ _ _ C L)as Cs.
assert(Ds:has_word st(strlit "dst")dst)by(unfold has_word;rewrite(lreach_lkeep(strlit "dst")put_body en _ _ eq_refl L);exact D).
pose proof(Qz100d.lr0 put_body en)as P.
unfold put_body,function_body in L;cbn[guestFn_rlp_put_u256 body]in L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[(-> & _)|(bm & lm & rm & mv & mz & _ & _ & _ & P1 & R1)];
[destruct Here as[Eq _];destruct Kind as[->| ->];discriminate Eq|].
destruct(HA _ _ _ _ _ P1)as(hp & Ptr & Ceiling).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P1 R1)as[(-> & _)|(ba & la & ra & av & az & Ea & Alloc & _ & P2 & R2)];
[destruct Here as[Eq _];destruct Kind as[->| ->];discriminate Eq|].
pose proof(lreach_code _ _ _ _ C P1)as Ca.
destruct(entry_locals _ _ _ ba la ra _ _ _ [ValWord(n2w 32)] Ca alloc_lookup_fields Ea eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?s0)=_=>destruct(heap_alloc_return s0 az (n2w 32) av Ca
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Alloc)as(base & Hp & Room & Limit & -> & _)end.
change(w2n heap_limit)with scratchStart in Room,Limit;
lazymatch type of Ptr with ?p=Some _=>change(p=Some(ValWord base))in Hp end;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Ceiling);change(w2n(n2w 32:word 64))with 32 in Room.
assert(Fn:FLOOKUP guest_table(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(scalar_bytes,One)))by(vm_compute;reflexivity).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> & ->)|(bt & lt0 & rt0 & nv & nz & Et & Run & _ & P3 & R3)].
- destruct Here as[<- <-];destruct(checked_scalar_call_argument _ _ _ b ls rt _ _ _ 1%nat _ _ Cs Enter Fn eq_refl eq_refl)as(out & -> & E & Out).
cbn[eval]in E;rewrite cont_here in E;injection E as <-.
apply(scalar_writes _ hp addr);[exact Cs|exact Out|lia].
- pose proof(lreach_code _ _ _ _ C P2)as Ct;pose proof Et as(vs & Av & Look & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Ct Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s0)=_=>destruct(tobe_ret s0 nz nv Ct Run)as(n & -> & Small)end.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(-> & ->)|(bb & lb & rb & vb & zb & _ & _ & _ & _ & Rest)].
2:{ pose proof(calls_callees _ _ _ _ (Qz1247.lreach_sub _ _ _ _ Rest) Here)as Bad;destruct Kind as[->| ->];cbn in Bad;destruct Bad as[Bad|[]];discriminate Bad. }
destruct Here as[<- <-];pose proof Enter as(vs2 & Av2 & _).
assert(Fb:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One)))by(vm_compute;reflexivity).
destruct(Qz1c7b.entry3 _ _ _ _ _ _ _ vs2 b ls rt Cs Fb Av2 Enter)as(d & src & k & -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av2)as(Ed & _ & Ek).
cbn[eval]in Ed,Ek;rewrite Ds in Ed;rewrite cont_here in Ek;injection Ed as <-;injection Ek as <-.
apply(short_bytes_writes _ dst n addr);[exact Cs| | |lia|lia];unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem put_writes {F}(en:state 64 F) dst addr:code en=guest_table ->has_word en(strlit "dst")dst ->
w2n dst+41<=scratchStart ->scratchStart<=w2n addr ->put_allocations en ->table_writes_separate put_body en addr.
Proof.
intros C D Fit High HA;apply writes_safe_separate;intros q u Visit.
destruct(first_called_scope _ _ _ _ Visit)as[L|(p & s & f & xs & b & ls & rt & Lex & Here & Entry & Path)].
- assert(Check:forallb(fun x=>match x with Store _ _|StoreByte _ _=>false|_=>true end)(subs put_body)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _ (Qz1247.lreach_sub _ _ _ _ L))as Ok;destruct q;try exact Logic.I;discriminate Ok.
- assert(Check:forallb(fun f=>bool_decide(f=strlit "u256_to_be_min") || bool_decide(f=strlit "rlp_encode_bytes") ||
checked_writer_sites(fun _=>false)(fun _ _=>true) 6 p f)(callees put_body)=true)by(vm_compute;reflexivity).
pose proof((proj1(forallb_forall _ _))Check f(calls_callees _ _ _ _ (Qz1247.lreach_sub _ _ _ _ Lex)Here))as Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(S:table_writes_separate b(set_locals ls(dec_clock s))addr).
{ destruct Mark as[Kind|Read].
- apply(put_children en s dst addr p f xs b ls rt C D Fit High HA Lex Here Entry);destruct Kind as[K|K];apply bool_decide_spec in K;auto.
- exact(checked_writer_sites_sound (fun _=>false)(fun _ _=>true) put_body en addr C ltac:(intros;discriminate)
6 p s f xs b ls rt(lreach_reached _ _ _ _ Lex)Here Read Entry). }
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End Qz1dff.
