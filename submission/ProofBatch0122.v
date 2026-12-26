From Candidate Require Import ProofBatch0094 ProofBatch0098 ProofBatch0099 ProofBatch0006 ProofBatch0000 ProofBatch0066 ProofBatch0002 ProofBatch0007 ProofBatch0054 ProofBatch0001 ProofBatch0023 ProofBatch0039 ProofBatch0003 ProofBatch0046 ProofBatch0077 ProofBatch0013 ProofBatch0062 ProofBatch0045 ProofBatch0109 ProofBatch0021 ProofBatch0010 ProofBatch0081 ProofBatch0036 ProofBatch0037 ProofBatch0056 ProofBatch0057 ProofBatch0043 ProofBatch0083 ProofBatch0011 ProofBatch0034 ProofBatch0061 ProofBatch0110 ProofBatch0106 ProofBatch0121 ProofBatch0107 ProofBatch0095 ProofBatch0089 ProofBatch0084 ProofBatch0075 ProofBatch0035 ProofBatch0012 ProofBatch0097 ProofBatch0022 ProofBatch0018 ProofBatch0096 ProofBatch0033 ProofBatch0014 ProofBatch0044 ProofBatch0088 ProofBatch0079 ProofBatch0053 ProofBatch0120 ProofBatch0085 ProofBatch0063 ProofBatch0092 ProofBatch0090 ProofBatch0004 ProofBatch0119 ProofBatch0091 ProofBatch0067 ProofBatch0055 ProofBatch0100 ProofBatch0028 ProofBatch0052 ProofBatch0064 ProofBatch0115 ProofBatch0118 ProofBatch0040 ProofBatch0058 ProofBatch0082 ProofBatch0080 ProofBatch0024 ProofBatch0116 ProofBatch0117 ProofBatch0086 ProofBatch0068 ProofBatch0102 ProofBatch0072 ProofBatch0009 ProofBatch0069 ProofBatch0073 ProofBatch0059 ProofBatch0051 ProofBatch0076 ProofBatch0087 ProofBatch0032 ProofBatch0038 ProofBatch0074 ProofBatch0026 ProofBatch0008 ProofBatch0019 ProofBatch0020 ProofBatch0005 ProofBatch0031 ProofBatch0025 ProofBatch0071 ProofBatch0042 ProofBatch0029 ProofBatch0048 ProofBatch0030 ProofBatch0047 ProofBatch0070 ProofBatch0049 ProofBatch0050 ProofBatch0027 ProofBatch0041 ProofBatch0060 ProofBatch0108.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation SubmissionModel NatE Challenge Observations.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List Arith.Wf_nat.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.

Module Qz2f80.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz21bc Qz23e8 Qz23e2 Qz23e5 Qz23e4 Qz2445 Qz2444 Qz243e Qz243d Qzdb Qz3 Qz13ae Qz46 Qze5 Qzdf8 Qzd8a Qz22 Qz2f0 Qz17 Qz2ff Qz60f Qz7e Qz9ff Qz50 Qz1957 Qz1a3 Qz5 Qz1181 Qz1d Qz96d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition anchored_launch (en:S)msg:=
exists bs pl rows n bo arr tx log builder fence first,
sourceBase<=w2n bs /\indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
readable_paid_keys en en bs tx msg fence first.

Lemma paid_start_recipient input ctxt s0 k lower (en entry final:S) child cr cm out msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start begin_generic en ->
lower<=clock(snd(evaluate(begin_generic,en))) ->anchored_launch en msg ->
reached begin_generic en(function_body guestFn_frame_start)entry ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word cm ->readable_start_mode entry child cr cm ->
transfer_arguments en entry cm ->
(forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) ->
(forall a,w2n a<scratchStart ->memory entry a=memory en a) ->
gas_cell final msg 32=gas_cell en msg 32.
Proof.
intros D start U P Root Time
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & Low & T & J & Rows)
At Run Ev Cur Fr Lo Gap Ptr Mode Args Keys Older.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D R (or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
assert(Ready:paid_heap_at en bs pl rows n bo arr tx log builder msg fence first final).
2:{ exact(proj1(proj2(proj2 Ready)) 32 (or_introl eq_refl)). }
refine(paid_start_post en bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(reached_return_time _ _ _ _ Pro))as TimeP.
destruct(readable_paid_prologue_tables en bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower en entry p child cm D U P Root eq_refl Di Bi
At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed & Move).
assert(A:active_child p child)by(change(active_child(state_frame p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply frame_slot_offset;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(paid_prologue_writers en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child (cr+n2w 103)%w lower r D Visit A Fr ltac:(lia) _ _ Seed Body Flow TimeP Move
(paid_dispatch_tables en bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(fresh_logs_above(state_frame p)child (cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(readable_paid_prologue_word input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
Qed.
End Qz2f80.

Module Qz2f81.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz239d Qz2969 Qz296a Qz239b Qz243b Qz243e Qz243d Qzdb Qz3 Qz2b0 Qz2a5 Qz1 Qz13d2 Qz13cd Qz13ce Qz46 Qz2b2 Qze5 Qz13af Qzdf8 Qzd8a Qz1b1a Qz4aa Qz17 Qz946 Qzdc8 Qz2b4 Qz504 Qzef7 Qz2ff Qz60f Qz2e4 Qzf54 Qzecc Qz7e Qz50 Qz51 Qz843 Qzeee Qzeba Qz1a3 Qz5 Qz1d Qz1c4b Qz96d Qz162 Qzf53 Qz5f.
Import Qz21bc Qz296b Qz44b.
Import Qz2972 Qz22 Qzd91 Qz4b7 Qz150.
Import Qz1140 Qz2f0 Qz2997 Qz2991 Qz1197 Qz27a6 Qz2b9 Qz113c Qzef9 Qzeed.
Import Qz2f7f Qz1bf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2f80.
Import Qz29c2.
Lemma generic_publication_packet input ctxt s0 k lower (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->(quiet_generic_arguments s \/readable_launch_rows s) ->
unpaired_releases_from Qz1d.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1d.entry_call (set_clock k s0) lower ->lower<=clock t ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
(readable_launch_rows s ->paid_packet_entry s t) /\
((forall root,readable_launch_rows s ->anchored_launch s root ->gas_cell t root 32=gas_cell s root 32) /\
exists child cr msg,active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\w2n cr+104<=w2n child /\w2n child+280<=w2n rec /\
frame_link t cr ev rec (n2w 1) msg /\
(gas_cell t child 112=panSem.Word msg /\w2n child+280<=w2n(msg+n2w 32)%w /\
transfer_arguments s t msg) /\
(quiet_generic_arguments s ->forall d:S,code d=guest_table ->
reached Qz1d.entry_call (set_clock k s0) frame_dispatch_call d ->quiet_path d s ->quiet_words d s t) /\
gas_cell t ev 112=gas_cell s ev 112 /\placed_frame_buffer t child).
Proof.
intros D Root Ms Ga Fr0 Gap0 Stack Rows U Pairs Time Run.
pose proof Ga as(ha & fa & sa & (_ & Fpa & Spa) & _ & _ & Floor0 & Fit & _).
pose proof Stack as((Ev & Old & Emp0 & _) & (base & cap & top & _ & _ & T & B & _) & _).
destruct Emp0 as(empty & Empty).
assert(Emp0:empty_word s)by(exists empty;exact Empty).
rewrite Spa in T;injection T as <-.
assert(Ar:child_arena s rec)by(exists fa,sa;auto).
assert(Geo:separated_records ev rec [])by(refine(conj Fr0(conj Gap0 _));intros f I;inversion I).
destruct(frame_mem_launch s t ev rec [] empty (proj1 Ms) Ev Empty Ar Geo Run)
as(site & last & msg & fp' & sp' & R & Launch & Cm & Valid & S0 & Fp' & Low & High & G & Addr & Stor & Zero & Mark & Keys & Len & Outer & Older & Qt & Args).
rewrite Spa in S0;injection S0 as <-.
destruct Ga as(hp & fp & sp & (Hp & Fp & Sp) & Order).
rewrite Fp in Fp';injection Fp' as <-;rewrite Sp in Spa;injection Spa as <-.
destruct(frame_mem_open_resume begin_generic s site last msg _ (proj1 Ms) Cm R Launch)
as(en & opened & frame & ready & endcall & rv & LocalOpen & M & K & Data & Open & After & AF & Scalars & Resumed & Last & Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s |+ (strlit "scratch_ptr",ValWord msg))by(rewrite <-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:arena_pointers en hp fp msg)by(unfold arena_pointers;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:ordered_arenas hp fp msg).
{ destruct Order as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 msg=true)by(apply ordinary_aligned_cell;rewrite(proj2 Ms)in Valid;exact Valid).
unfold ordered_arenas;repeat split;assumption ||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_ & Limit & Floor & _).
pose proof P as(_ & Fe & Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(returned_frame_open_length en opened ev msg fp msg _ frame Me Ee M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w & W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:continuation_word en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(frame_open_separation en opened ev fp msg frame (proj1 Me) Ee Fe Se Floor Low Before Fr0 Open)as(child & -> & Fr & End & _).
pose proof(mapped_preserved _ _ _ _ Open Me)as Mo.
pose proof(open_preserves_arenas en opened _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open Post)
as(cc & cr & [= <-] & Act & Cur & Bottom & Gap & Placed & _).
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(frame_open_saved_link en opened ev rec(n2w 1)msg _ (proj1 Me) Ee Prev K M Open)
as(c & r & [= <-] & _ & Cr & OldLink).
rewrite Cur in Cr;injection Cr as <-.
assert(Lready:frame_link ready cr ev rec (n2w 1)msg)by(change(frame_link(state_frame ready)cr ev rec(n2w 1)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark & W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2 & W2).
destruct(resume_credit begin_generic s ready endcall cr ev rec (n2w 1) msg mark mark2 rv
After Mr CurR Lready W1 W2 Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Keep & Link & _ & _ & Body & Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(frame_open_disjoint_memory en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom(load_cell_word en msg 40)(load_cell_word en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(opening_heap_frame en opened ev (n2w 1) msg hp fp msg _ Me Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off & Off & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite (Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->gas_cell entry msg i=gas_cell site msg i).
{ intros i I;apply HighCell;rewrite frame_slot_offset by lia;lia. }
assert(Final:memory_globals t=memory_globals final).
{ transitivity(memory_globals last);[exact(f_equal (@memory_globals _) Outer)|rewrite Last;exact Fin]. }
assert(Ev':active_child entry child)by(unfold active_child;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:gas_cell entry child 112=panSem.Word msg).
{ unfold gas_cell;rewrite Above;[exact Msg|rewrite frame_slot_offset by lia;lia]. }

assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite (Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[apply Older;left;lia|].
intros(i & I & ->);rewrite frame_slot_offset in H by lia;lia. }
pose proof(opening_keeps_registered en opened entry s msg (proj1 Me) Gen Gentry _ Open)as Registered.
assert(PaidReady:readable_launch_rows s ->readable_start_mode entry child cr msg).
{ intro LiveRows.
split.
+ apply NNPP;intro Miss.
refine(missing_readable_launch_rows s entry site msg hp _ _ (fun i I=>Fields i ltac:(lia)) Args Miss LiveRows).
* constructor.
-- exact Hp.
-- unfold heap_ptr_at;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _ (or_intror(or_introl eq_refl))).
-- exact(Registered _ (or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
* assert(Check:call_global_check (strlit "journal")(preserves_key (strlit "journal") 10)(function_body guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(full_globals_sound _ _ (preserves_key_sound _ 10) _ Check en opened _ (proj1 Me) Open),Gen,FLOOKUP_UPDATE;reflexivity.
+ split.
2:{ destruct(opened_child_handle_layout en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3) Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5) Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(fresh_log_fields_memory_frame opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite frame_slot_offset in Later by lia;lia. }
destruct(frame_open_operand_stack en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open)
as(ch & cr0 & base0 & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
split.
{ intros LiveRows.
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Ptr(conj (PaidReady LiveRows)(conj _(conj Registered OlderEntry)))))))))))).
intros sender recipient Caller To.
rewrite (Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
split.
{ intros root LiveRows RootTables.
unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final).
refine(paid_start_recipient input ctxt s0 k lower s entry final child cr msg out root
D U Pairs Root _ RootTables LocalStart Body Ev' Cur' Fr Bottom Gap Ptr (PaidReady LiveRows) _ Registered OlderEntry).
- rewrite Run;exact Time.
- intros sender recipient Caller To.
rewrite (Fields 16 ltac:(lia)),(Fields 32 ltac:(lia)).
exact(Args sender recipient Caller To). }
assert(Observed:(quiet_transfer entry msg \/readable_start_mode entry child cr msg) /\active_child final child /\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\observed_equal entry final child cr /\
gas_cell final child 112=gas_cell entry child 112).
{ destruct Rows as[Quiet|Rows].
- assert(Q:quiet_transfer entry msg).
{ exact(upper_quiet_transfer site entry msg(w2n msg)Room(N.le_refl _)(mapped_addrs site entry Msite Men) HighCell (Qt Quiet)). }
destruct(quiet_start_links input ctxt s0 k entry final child cr msg out D
(reached_trans _ _ _ _ _ _ Root LocalStart) Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef & CurF & Watch & _ & Pointer).
exact(conj (or_introl Q)(conj Ef(conj CurF (conj Watch Pointer)))).
- pose proof(PaidReady Rows)as Q.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(readable_paid_start_links input ctxt s0 k lower entry final child cr msg out D U Pairs (N.le_trans _ _ _ Time Cl)
(reached_trans _ _ _ _ _ _ Root LocalStart) Ev' Cur' Fr Bottom Gap Ptr Q Body)as(Ef & CurF & Watch & _ & Pointer).
exact(conj (or_intror Q)(conj Ef(conj CurF (conj Watch Pointer)))). }
destruct Observed as(Mode & Ef & CurF & Watch & Pointer).
exists child,cr,msg.
split;[unfold active_child;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split;[|split;[|split]]]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->gas_cell t cr i=gas_cell entry cr i).
{ intros i I Ne;unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(band_observes_link child cr cr i Gap (or_introl eq_refl) I Ne)). }
unfold frame_link;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by lia;lia.
- assert(Top:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite frame_slot_offset by lia;lia).
split.
{ unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
split;[exact Top|].
intros sender recipient Caller To.
assert(Same:forall i,i=16 \/i=32 ->gas_cell t msg i=gas_cell site msg i).
{ intros i I;rewrite <-(Fields i ltac:(lia));unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final).
apply Watch;split;[right;rewrite frame_slot_offset by lia;lia|].
intro E;apply(f_equal (@w2n 64))in E;rewrite !frame_slot_offset in E by lia;lia. }
rewrite !Same by auto;exact(Args sender recipient Caller To).
- intros Quiet d DispatchCode Site Path.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D
(reached_trans _ _ _ _ _ _ Root LocalStart) (or_introl eq_refl))as Emp.
refine(quiet_start_words input ctxt s0 k d s entry final t child cr msg out D DispatchCode Site Path
LocalStart Men Emp Ev' Cur' Fr Bottom Gap Ptr _ Body Final OlderEntry
(Registered _ (or_intror(or_introl eq_refl))) (Registered _ (or_introl eq_refl))).
exact(upper_quiet_transfer site entry msg(w2n msg)Room(N.le_refl _)(mapped_addrs site entry Msite Men) HighCell (Qt Quiet)).
- split.
{ assert(H:w2n(ev+n2w 112)%w=w2n ev+112).
{ apply frame_slot_offset;pose proof Fr0 as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;lia. }
unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final).
rewrite Watch.
- rewrite HighCell by lia;apply Older;right;split;[lia|].
intros i I E;apply(f_equal (@w2n 64))in E;rewrite H,frame_slot_offset in E by
(pose proof Fr0 as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;
change(dimword 64)with 18446744073709551616;cbn in I;intuition lia).
cbn in I;intuition lia.
- split;[right;lia|].
intro E;apply(f_equal (@w2n 64))in E;rewrite H,frame_slot_offset in E by lia;lia. }
destruct(frame_open_buffer en opened ev (n2w 1) msg _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Ee Cont K M Open)
as(other & [= <-] & _ & _ & Buffer).
assert(Buf:placed_frame_buffer entry child).
{ refine(buffer_fields_transfer opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold buffer_offset in I;apply Above;rewrite frame_slot_offset by lia;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Hit (or_introl eq_refl))as Emp.
refine(buffer_data_transfer final t child Final _).
destruct Mode as[Qt0|Paid].
+ refine(initialized_quiet_start_buffer input ctxt s0 k entry final child cr out D Hit Men
(conj Ev'(conj Cur'(conj Emp _)))Fr Gap _ Body Buf).
* assert(Kept:forall i,List.In i [8;16;232] ->gas_cell entry child i=gas_cell opened child i).
{ intros i I;apply Above;rewrite frame_slot_offset by(cbn in I;intuition lia);lia. }
destruct Placed as(b & h & n & f & top0 & W).
exists b,h,n,f,top0;rewrite !Kept by(cbn;tauto);now rewrite Gentry.
* change(quiet_transfer entry(theWord(gas_cell entry child 112)));rewrite Ptr;exact Qt0.
+ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
exact(proj2(proj2(paid_start_buffer input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs
(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ LocalStart Run Body)) Body Buf))).
Qed.

Lemma generic_publication_records input ctxt s0 k lower (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->(quiet_generic_arguments s \/readable_launch_rows s) ->
unpaired_releases_from Qz1d.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1d.entry_call (set_clock k s0) lower ->lower<=clock t ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
(forall root,readable_launch_rows s ->anchored_launch s root ->gas_cell t root 32=gas_cell s root 32) /\
exists child cr msg,active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\w2n cr+104<=w2n child /\w2n child+280<=w2n rec /\
frame_link t cr ev rec (n2w 1) msg /\
(gas_cell t child 112=panSem.Word msg /\w2n child+280<=w2n(msg+n2w 32)%w /\
transfer_arguments s t msg) /\
(quiet_generic_arguments s ->forall d:S,code d=guest_table ->
reached Qz1d.entry_call (set_clock k s0) frame_dispatch_call d ->quiet_path d s ->quiet_words d s t) /\
gas_cell t ev 112=gas_cell s ev 112 /\placed_frame_buffer t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
exact(proj2(generic_publication_packet input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run)).
Qed.

Lemma generic_publication_layout input ctxt s0 k lower (s t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) begin_generic s ->
mapped s ->guest_arenas s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->(quiet_generic_arguments s \/readable_launch_rows s) ->
unpaired_releases_from Qz1d.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1d.entry_call (set_clock k s0) lower ->lower<=clock t ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists child cr msg,active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\w2n cr+104<=w2n child /\w2n child+280<=w2n rec /\
frame_link t cr ev rec (n2w 1) msg /\
(gas_cell t child 112=panSem.Word msg /\w2n child+280<=w2n(msg+n2w 32)%w /\
transfer_arguments s t msg) /\
(quiet_generic_arguments s ->forall d:S,code d=guest_table ->
reached Qz1d.entry_call (set_clock k s0) frame_dispatch_call d ->quiet_path d s ->quiet_roots d s t) /\
gas_cell t ev 112=gas_cell s ev 112 /\placed_frame_buffer t child.
Proof.
intros D Root Ms Ga Fr Gap Stack Rows U P Time Run.
destruct(proj2(generic_publication_records input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U P Time Run))
as(child & cr & msg & A & C & F & G & H & L & T & Keep & Rest).
exists child,cr,msg;split;[exact A|split;[exact C|split;[exact F|split;[exact G|split;[exact H|split;[exact L|split;[exact T|]]]]]]].
split;[|exact Rest].
intros Q d Code At Path;exact(quiet_words_root d s t (Keep Q d Code At Path)).
Qed.
End Qz2f81.

Module Qz2f82.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz239d Qz2969 Qz296a Qz239b Qz243b Qz243e Qz243d Qzdb Qz3 Qz2b0 Qz2a5 Qz1 Qz13d2 Qz13cd Qz13ce Qz46 Qz2b2 Qze5 Qz13af Qzdf8 Qzd8a Qz1b1a Qz4aa Qz17 Qz946 Qzdc8 Qz2b4 Qz504 Qzef7 Qz2ff Qz60f Qz2e4 Qzf54 Qzecc Qz7e Qz50 Qz51 Qz843 Qzeee Qzeba Qz1a3 Qz5 Qz1d Qz1c4b Qz96d Qz162 Qzf53 Qz5f.
Import Qz296b Qz44b.
Import Qz2972 Qz22 Qzd91 Qz4b7 Qz150.
Import Qz1140 Qz2f0 Qz2997 Qz2991 Qz1197 Qz27a6 Qz2b9 Qz113c Qzef9 Qzeed.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz2f7d Qz2f81 Qz2974 Qz2977 Qz2973 Qz2978 Qz2866 Qz2853 Qz2245 Qz1bf Qz2856 Qz96b Qz13a3.
Import ListNotations.

Theorem generic_child_publication input ctxt s0 k lower (d s t u:S) ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d begin_generic s ->
nested_frames root stack ((ev,rec)::tail) ->executing_stack_state s ev rec ->
placed_frame_buffer s ev ->parent_push_fits s ev ->observed_equal d s ev rec ->
(quiet_generic_arguments s \/readable_launch_rows s) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
lower<=clock t ->memory_globals u=memory_globals t ->
child_publication start d d u ev rec tail lower.
Proof.
intros D start U P Site At N St Pl Fits Obs Mode Run Time Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(generic_arenas input ctxt s0 k lower s D U P Root (N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)))as Ga.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
assert(Keep:forall a,w2n rec<=w2n a ->(forall i,List.In i [144;152;216] ->a<>(ev+n2w i)%w) ->memory u a=memory s a).
{ rewrite(f_equal fst Eq:memory u=memory t).
destruct Mode as[Qt|Rows].
- exact(quiet_upper input ctxt s0 k s t ev rec D Root Ms Ga Fr Gap St Qt Run).
- exact(paid_upper input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Rows U P Time Run). }
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split.
- intros a A;rewrite Keep;[exact(Obs a A)| |].
+ destruct A as([(i & Small & ->)|Hi] & _);[rewrite Off by lia;lia|lia].
+ intros i I E;subst a;destruct A as([(j & Small & J)|Hi] & _).
* apply(f_equal w2n)in J;rewrite !Off in J by(cbn in I;intuition lia);lia.
* rewrite Off in Hi by(cbn in I;intuition lia);cbn in I;intuition lia.
- split.
+ refine(popped_bank s u ev rec tail root stack N St Fits _).
intros i I;apply Keep;[rewrite Off by(cbn in I;intuition lia);lia|].
intros j J H;apply(f_equal w2n)in H;rewrite !Off in H by(cbn in I,J;intuition lia);cbn in I,J;intuition lia.
+ split.
* intros Diff r Cur.
rewrite(f_equal snd Eq:globals u=globals t)in Cur.
destruct(published_buffer input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run r Cur)as(Origin & Ready & _).
split;[exact(capture_frame d t u ev r lower Eq(generic_capture input ctxt s0 k lower d s t ev rec D Root At Ms Ga Fr Gap St Mode U P Time Run Pl r Cur))|].
split;[exact(record_at_exit_run start d u t r _ _ _ At Run (f_equal fst Eq) Origin)|].
intros child A;refine(ready_operand_data t u child r Eq(Ready child _)).
unfold active_child in A;now rewrite(f_equal snd Eq:globals u=globals t)in A.
* destruct(generic_publication_layout input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run)
as(child & cr & msg & Act & C & Fc & G & L & Link & _ & _ & _ & B).
exists child,cr,(n2w 1),msg.
unfold active_child,frame_link,gas_cell;rewrite(f_equal snd Eq:globals u=globals t),(f_equal fst Eq:memory u=memory t).
assert(NZ:(n2w 1:word 64)<>n2w 0)by(intro FalseWord;discriminate FalseWord).
exact(conj Act(conj C(conj Fc(conj G(conj L(conj NZ(conj Link(buffer_data_transfer t u child Eq B)))))))).
Qed.
End Qz2f82.

Module Qz2f83.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1f45 Qz51 Qz1f43 Qz1f44 Qz1ca3 Qzdb Qz1c2a Qz3 Qz1 Qz1853 Qz46 Qze5 Qzd8a Qz473 Qz191 Qz17 Qz971 Qz2e4 Qz5 Qz152 Qzda Qzf70.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.




(* The inherited address comes from the operand prefix, before the
   funds check. Only that branch reads through the parent message. *)
Definition paid_operand {F}(a en:state 64 F) ev :=
exists sender recipient,has_word en(strlit "caller")sender /\has_word en(strlit "to")recipient /\
(recipient=(ev+n2w 240)%w \/
exists pm,gas_cell a ev 112=panSem.Word pm /\
(operand_safe ev(pm+n2w 32)%w ->gas_cell a pm 32=panSem.Word recipient)).

Lemma paid_operand_data {F}(a h en:state 64 F) ev:
memory_globals h=memory_globals a ->paid_operand h en ev ->paid_operand a en ev.
Proof.
intros Data;unfold paid_operand,gas_cell;rewrite(f_equal fst Data:memory h=memory a);auto.
Qed.

Lemma paid_operand_at {F}(h u en:state 64 F) ev op tgt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
caller_path funds_mark tgt u(function_body(opcode_decl op))h ->
paid_addresses u en ->paid_operand h en ev.
Proof.
intros Op M Fr Ev Path (sender & recipient & Caller & To & LocalTo & _).
destruct(funds_addresses h u ev op tgt Op M Fr Ev Path)
as(pm & dest & Ptr & _ & Actual & Kind).
unfold has_word in Actual;rewrite LocalTo in Actual;injection Actual as <-.
exists sender,recipient;refine(conj Caller(conj To _)).
destruct Kind as[Mask|Inherited];[now left|right;exists pm;auto].
Qed.
End Qz2f83.

Module Qz2f84.
Import Base.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz231c Qz23d1 Qz96d Qz231a Qz231b Qz2c8 Qz256 Qzd95 Qzdb Qz3 Qz1 Qze5 Qzd8a Qzf67 Qz473 Qz1c39 Qz191 Qz17 Qz971 Qz63 Qz2ff Qz10 Qzf54 Qz7e Qz50 Qz51 Qz255 Qz19b Qz5.
Open Scope N_scope.
Import finite_map.
Local Opaque evaluate guest_table.
Import asm.



Definition quiet_operand {F}(a en:state 64 F) ev :=
exists pm,gas_cell a ev 112=panSem.Word pm /\quiet_recipient en ev pm.

Lemma dispatched_quiet_operand {F} op p (a h t en:state 64 F) ev ret:
(op=244 \/op=250) ->function_body(opcode_decl op)=p ->
mapped h ->frame_record ev ->active_child a ev ->memory_globals h=memory_globals a ->
evaluate(p,h)=(Some(panSem.Return ret),t) ->
reached p h begin_generic en ->quiet_operand a en ev.
Proof.
intros Op <- M Fr Ev Data Run At.
assert(Args:fst(started_parts(function_body(opcode_decl op)))=fst(started_parts(operand_suffix op)))
by(destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target started_mark nil (function_body(opcode_decl op))=
Some(DecCall(strlit "started")One(strlit "generic_call")
(fst(started_parts(function_body(opcode_decl op))))Qz1c39.after_started))
by(destruct Op as[->| ->];reflexivity).
destruct(checked_recipient_post op _ h t ret eq_refl Op Args Cut M Run)
as(pre & actual & mid & flag & post & fin & _ & _ & Entry & _ & Recipient & _).
pose proof(quiet_generic_unique op h en actual Op (proj1 M) At Entry)as <-.
assert(Active:active_child h ev)by(unfold active_child;rewrite(f_equal snd Data:globals h=globals a);exact Ev).
destruct(Recipient ev Fr Active)as(pm & Slot & Key).
exists pm;split;[unfold gas_cell;rewrite <-(f_equal fst Data:memory h=memory a);exact Slot|exact Key].
Qed.
End Qz2f84.

Module Qz2f85.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz239f Qz22b1 Qz2453 Qz242d Qz2222 Qz1f42 Qzdb Qz3 Qz4ac Qz13ae Qz436 Qz1bf Qze5 Qzdf8 Qzd8a Qz946 Qz60f Qz7e Qz51 Qz1a3 Qz5 Qz1181 Qz1d Qz1c8 Qz889.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* The ordinary transaction may run arbitrary initcode. The child heap
   theorem only needs a readable sender and an allocated recipient. *)
Lemma creation_post_reserved input ctxt s0 k lower (d u entry fin:S) child cr m sender key out
bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call d ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
reached frame_dispatch_call d (function_body guestFn_frame_start)entry ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word m ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
indexed_transfer_tables entry bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
gas_cell entry m 16=panSem.Word sender ->gas_cell entry m 32=panSem.Word key ->
readable_key bs tx msg fence first entry sender ->created_key entry bs tx msg fence first key ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->
memory_globals u=memory_globals fin ->
created_key u bs tx msg fence first key /\
(forall i,List.In i [32;152;160] ->gas_cell u msg i=gas_cell entry msg i).
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh Tables Journal Floor Sent Addr Sender K Body End.
assert(Id:switch_heap entry entry bs tx msg fence first).
{ split;[intros own R;exact R|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Tables)))as Fields.
unfold remaining_links;split;apply Fields;cbn[tx_rows List.In];tauto. }
pose proof(readable_creation_child_heap entry bs pl rows n bo arr tx log builder msg fence first
input ctxt s0 k lower entry fin child cr m sender key out D U P
(reached_trans _ _ _ _ _ _ Site At) Body
(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body))
(N.le_trans sourceBase (w2n sponge_frontier) _ ltac:(vm_compute;discriminate) Floor)
Act Cur Fr Low Gap Ptr Order Fresh (conj Tables Id) Journal Sent Addr Sender K)as Post.
destruct(evaluate_invariants _ _ _ _ Body)as(Df & _ & Bf & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Du & _ & Bu & _).
assert(Dom:memaddrs u=memaddrs fin)by(now rewrite Du,Df,(reached_domain _ _ _ _ At)).
assert(Byte:be u=be fin)by(now rewrite Bu,Bf,(reached_byte_order _ _ _ _ At)).
split.
- refine(created_key_keep fin u _ _ _ _ _ _ _ (created_key_keep entry fin _ _ _ _ _ _ (proj1(proj2 Post)) K)).
intros owns R;exact(proj1(relocation_data fin u bs tx msg fence first End Dom Byte owns R)).
- intros i I;unfold gas_cell;rewrite(f_equal fst End:memory u=memory fin).
exact(proj1(proj2(proj2 Post)) i I).
Qed.

Definition transfer_seed (entry:S) m key:=
gas_cell entry m 32=panSem.Word key /\
exists bs pl rows n bo arr tx log builder anchor fence first sender,
indexed_transfer_tables entry bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\
w2n sponge_frontier<=w2n bs /\gas_cell entry m 16=panSem.Word sender /\
readable_key bs tx anchor fence first entry sender /\created_key entry bs tx anchor fence first key.
End Qz2f85.

Module Qz2f86.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz239f Qz22b1 Qz2453 Qz242d Qz2222 Qz1f42 Qzdb Qz3 Qz4ac Qz13ae Qz436 Qz1bf Qze5 Qzdf8 Qzd8a Qz946 Qz60f Qz7e Qz51 Qz1a3 Qz5 Qz1181 Qz1d Qz1c8 Qz889.
Import Qz2f85 Qzde9 Qz1176 Qz1ebf.
Import Qz46 Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


(* Fix the enclosing receipt message before unpacking the launch tables.
   The child message m is in scratch space and can differ from anchor. *)
Definition receipt_launch_rows {F}(s:state 64 F) m anchor :=
exists bs pl rows n bo arr tx log builder fence first sender key,
indexed_transfer_tables s bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n sponge_frontier<=w2n bs /\
gas_cell s m 16=panSem.Word sender /\gas_cell s m 32=panSem.Word key /\
(separated_block_account_key bs sender \/created_key s bs tx anchor fence first sender) /\created_key s bs tx anchor fence first key.

Lemma receipt_open_rows (s entry:S) m anchor hp:
table_heap_frame s entry hp hp ->
FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
(forall off,off<=168 ->gas_cell entry m off=gas_cell s m off) ->
receipt_launch_rows s m anchor ->receipt_launch_rows entry m anchor.
Proof.
intros Frame J Cells (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & sender & key &
(R & Ix & Fld & Links) & Log & Mark & Send & Recv & A & B).
pose proof(indexed_table_heap_frame s entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,key.
rewrite J,Cells,Cells by lia.
refine(conj Tables(conj Log(conj Mark(conj Send(conj Recv _))))).
assert(Lift:forall k,created_key s bs tx anchor fence first k ->created_key entry bs tx anchor fence first k).
{ intros k K;refine(created_key_keep s entry _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(relocation_heap s entry bs tx anchor fence first hp hp Frame X Y)). }
split;[destruct A as[Sep|H];[now left|right;exact(Lift sender H)]|exact(Lift key B)].
Qed.

Lemma receipt_start_key input ctxt s0 k lower (d u entry fin:S) child cr m key out anchor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call d ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
reached frame_dispatch_call d (function_body guestFn_frame_start)entry ->
active_child entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
frame_record child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
gas_cell entry child 112=panSem.Word m ->
scratch_order(w2n cr)(globals entry) ->fresh_logs_above entry child (cr+n2w 103)%w ->
receipt_launch_rows entry m anchor ->gas_cell entry m 32=panSem.Word key ->
evaluate(function_body guestFn_frame_start,entry)=(Some(panSem.Return out),fin) ->
memory_globals u=memory_globals fin ->
(exists bs tx fence first,created_key u bs tx anchor fence first key) /\
gas_cell u anchor 32=gas_cell entry anchor 32.
Proof.
intros D start U P Site Run Time At Act Cur Fr Low Gap Ptr Order Fresh
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & sender & addr &
Tables & J & Floor & Sent & Addr & Sender & Key) Read Body End.
rewrite Read in Addr;injection Addr as <-.
pose proof(creation_post_reserved input ctxt s0 k lower d u entry fin child cr m sender key out
bs pl rows n bo arr tx log builder anchor fence first D U P Site Run Time At Act Cur Fr Low Gap
Ptr Order Fresh Tables J Floor Sent Read Sender Key Body End)as(K & Words).
split;[|exact(Words 32 (or_introl eq_refl))].
exists bs,tx,fence,first;exact K.
Qed.

Lemma receipt_open_recipient (s entry:S) m anchor hp:
table_heap_frame s entry hp hp ->receipt_launch_rows s m anchor ->
gas_cell entry anchor 32=gas_cell s anchor 32.
Proof.
intros Frame (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & first & _ & _ &
((h & _ & _ & _ & H & _ & _ & _ & _ & _ & Fit & Bound & _) & _) & _).
destruct Frame as[Ptr _ _ _ _ _ _ _ Older].
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-.
pose proof(w2n_lt hp);unfold gas_cell;apply Older;rewrite frame_slot_offset by lia;lia.
Qed.
End Qz2f86.

Module Qz2f87.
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
Import Qz22b1 Qz2404 Qz23fb Qz242d Qz1a59 Qz2416 Qzd59 Qz198 Qzdb Qz2b9 Qz1 Qz2ee0 Qz2ee2 Qz2ef3 Qz2ee9 Qz2eeb Qz2f64 Qz436 Qz1bf Qz46 Qze5 Qz1f25 Qz17 Qz946 Qz2f66 Qz2ff Qz60f Qz2ef0 Qzf5b Qz7e Qz2f86 Qz96b Qz1a3 Qz5 Qz1d6a Qz1181 Qz1d Qz4b.
Import Qz67b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition launch_for(s:S)(msg:word 64):=
exists bs pl rows n bo arr tx log builder fence first m ca sender sp fp,
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n sponge_frontier<=w2n bs /\
has_word s(strlit "cm")m /\
gas_cell s m 32=panSem.Word ca /\created_key s bs tx msg fence first ca /\
gas_cell s m 16=panSem.Word sender /\readable_key bs tx msg fence first s sender /\
has_word s(strlit "child_mark")sp /\has_word s(strlit "child_mem_mark")fp /\
w2n m+176<=w2n sp /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp).

Lemma launch_for_open (s:S) m msg:
has_word s(strlit "cm")m ->launch_for s msg ->receipt_launch_rows s m msg.
Proof.
intros Cm (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & cm & ca & sender & sp & fp &
Tables & J & Floor & Name & Addr & New & Sent & Read & _).
unfold has_word in Cm,Name;rewrite Cm in Name;injection Name as <-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,sender,ca.
exact(conj Tables(conj J(conj Floor(conj Sent(conj Addr(conj Read New)))))).
Qed.

Lemma launch_forget (s:S):launch_index s <->exists msg,launch_for s msg.
Proof.
split.
- intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & I).
exists msg,bs,pl,rows,n,bo,arr,tx,log,builder;exact I.
- intros(msg & bs & pl & rows & n & bo & arr & tx & log & builder & I).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg;exact I.
Qed.

Theorem prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower (d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->created_key s bs tx msg fence first ca ->
has_word s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(child_prelude,s)=(None,z) ->
(forall a,contained_word msg 176 a ->memory z a=memory s a) /\
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first /\
created_key z bs tx msg fence first ca /\preserves_reservations s z bs tx msg fence first /\
creation_keys s z /\(forall a,scratchStart<=w2n a ->w2n m<=w2n a ->memory z a=memory s a).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(prelude_trace_run s z m ca (proj1 M) Cm Kind Cell Pre)as
(a & b & c & v & e & f & A & (At & _ & ret & Del) & B & (Ct & Addr & rv & Mark) & E & (Et & Arg & r & Inc) & F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite <-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd (proj1 journal_globals_fixed));exact J. }
destruct(prelude_frame_tables s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta & Ka).
destruct(child_indexed_destroy input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka (eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd) Del)
as(Tb & Kb & Step & High & DelKeep).
destruct(prelude_frame_tables b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc & Kc).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & MarkKeep).
pose proof(created_key_keep c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(prelude_frame_tables v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te & Ke).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Close:creation_keys s e).
{ intros key In.
rewrite(f_equal globals E:globals e=globals v),
(creation_writer_keys c v guestFn_mark_account_created rv (proj1 Mc) (or_intror(or_introl eq_refl)) Mark key In),
(f_equal globals B:globals c=globals b),
(creation_writer_keys a b guestFn_destroy_storage ret (proj1 Ma) (or_introl eq_refl) Del key In),
(f_equal globals A:globals a=globals s);reflexivity. }
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re (proj1 journal_globals_fixed))Jd).
assert(Se:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(indexed_nonce_words input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg (or_intror Ke) Je Floor Inc ltac:(lia))as(NonceKeep & Tf & N).
pose proof(proj2(indexed_nonce_high input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r m
D Root Re U P Me Te Arg (or_intror Ke) Je Se Floor Inc ltac:(lia)))as Above.
destruct(prelude_frame_tables f z bs pl rows n bo arr tx log builder msg fence first ca F Tf
(created_key_keep e f _ _ _ _ _ _ N Ke))as(Tz & Kz).
assert(All:preserves_reservations s z bs tx msg fence first).
{ intros owns R.
apply(preserve_reservations_frame f z _ _ _ _ _ F),N,(preserve_reservations_frame v e _ _ _ _ _ E),Keep,
(preserve_reservations_frame b c _ _ _ _ _ B).
exact(proj1(proj2 Step owns(preserve_reservations_frame s a _ _ _ _ _ A owns R))). }
refine(conj _(conj Tz(conj Kz(conj All(conj _ _))))).
- intros addr C;rewrite(f_equal memory F:memory z=memory f),(NonceKeep addr C),
(f_equal memory E:memory e=memory v),(MarkKeep addr C),
(f_equal memory B:memory c=memory b),(DelKeep addr C),(f_equal memory A:memory a=memory s);reflexivity.
- intros key In;rewrite(f_equal globals F:globals z=globals f),
(nonce_keys_keep e f m r Me Se Inc key In);exact(Close key In).
- intros addr Lo Cap;change(w2n heap_limit)with scratchStart in Hi.
rewrite(f_equal memory F:memory z=memory f),(Above addr Lo Cap),(f_equal memory E:memory e=memory v),
(Hi addr Lo),(f_equal memory B:memory c=memory b),(High addr Lo),(f_equal memory A:memory a=memory s);reflexivity.
Qed.

Theorem launch_prelude_for msg input ctxt s0 k lower (d u s z o:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->mapped s ->reached frame_dispatch_call d open_target z ->launch_for s msg ->has_word s(strlit "kind")(n2w 2) ->
(forall key,key=strlit "cm" \/List.In key resume_args ->FLOOKUP(locals z)key=FLOOKUP(locals s)key) ->qbb o ev rec s ->
evaluate(child_prelude,s)=(None,z) ->parent_push_fits s ev ->launch_for z msg /\parent_push_fits z ev /\
gas_cell z msg 32=gas_cell s msg 32.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M Hit
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & m & ca & sender & sp & fp & T & J & Floor & Cm & Cell & K & From & Read & Ms & Fs & Room & Sp & Fp) Kind Names I Pre Fits.
destruct(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u s z
D U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre)as(Words & Tz & Kz & All & Close & Above).
destruct(executing_scratch_ptr s ev rec(proj1(proj1 I)))as(top & H & Bound & Cap).
rewrite Sp in H;injection H as <-.
split.
2:{ split;[refine(fits_high s z ev Fe Fits _);intros addr L;apply Above;lia|].
pose proof(proj1 T)as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit & Bound0 & _).
pose proof(w2n_lt hp);unfold gas_cell;apply Words;unfold contained_word;rewrite frame_slot_offset by lia;lia. }
assert(Cells:forall i,i<176 ->gas_cell z m i=gas_cell s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k d open_target z _ D Root Hit (proj1 journal_globals_fixed))
(eq_trans(eq_sym(dispatch_journal input ctxt s0 k d _ s _ D Root Rd (proj1 journal_globals_fixed)))J)).
- unfold has_word;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|R];[now left|right;exact(created_key_keep s z _ _ _ _ _ _ All R)].
- unfold has_word;rewrite Names by (right;left;reflexivity);exact Ms.
- unfold has_word;rewrite Names by (right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
End Qz2f87.

Module Qz2f88.
Import Parameters SourceSemantics SourceAllocation.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2342 Qz22b1 Qz2404 Qz23fb Qz23f7 Qz2408 Qz240c Qz2343 Qz23ef Qz242d Qz1a59 Qzd59 Qzdb Qz3 Qz1 Qz1cad Qz2f63 Qz2ef3 Qz2ee9 Qz2f64 Qz2f62 Qz1f27 Qz13ce Qz436 Qz1bf Qz46 Qze5 Qzdf8 Qzd8a Qz22 Qz1176 Qz1ebf Qz1f25 Qz17 Qz946 Qz2ff Qz2f0b Qz60f Qz7e Qz50 Qz2f87 Qz1a3 Qz1a51 Qz5 Qz1d6a Qz1181 Qz1d Qz162 Qz1c8 Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition contract_for {F}(s:state 64 F) ev msg:=exists bs pl rows n bo arr tx log builder fence first ca sender,
frame_record ev /\active_child s ev /\
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
has_word s(strlit "sender_address")sender /\(separated_block_account_key bs sender \/created_key s bs tx msg fence first sender) /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\w2n sponge_frontier<=w2n bs /\
has_word s(strlit "contract_address")ca /\created_key s bs tx msg fence first ca.

Lemma contract_gas_for (s t:S) ev msg:
contract_for s ev msg ->gas_step s t ev ->gas_locals s t ->contract_for t ev msg.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender &
Fr & Act & Ix & Sender & Key & J & Floor & K & Created) (G & D & B & W) Names.
assert(Outer:outer_frame s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(outer_effect s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj _(conj _(conj _(conj(readable_key_regions bs tx msg fence first s t sender Pass Key)
(conj _(conj Floor(conj _(created_key_regions s t bs tx msg fence first ca Pass Created))))))))).
- unfold active_child;rewrite G;exact Act.
- pose proof(proj1 Ix)as(hp & old & fresh & warm & Ptr & Align & Lim & _).
destruct Ix as(R & Reads & Fields & Links).
refine(indexed_table_heap_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold heap_ptr_at;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply (proj2(proj2(proj2 Outer)));left.
assert(H:w2n heap_limit<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
- unfold has_word;rewrite Names by(right;reflexivity);exact Sender.
- rewrite G;exact J.
- unfold has_word;rewrite Names by(left;reflexivity);exact K.
Qed.

Theorem flow_start_for (s w a stop:S) bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v:
mapped s ->reached gc_rest2 s sc_call w ->reached gc_rest2 s (nonce_tail false)a ->
evaluate(nonce_tail false,a)=(v,stop) ->create_flow v ->
frame_record ev ->executing_stack_state s ev rec ->creation_keys s a ->
indexed_transfer_tables a bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word a(strlit "contract_address")ca ->has_word a(strlit "sender_address")sender ->
created_key a bs tx msg fence first ca ->readable_key bs tx msg fence first a sender ->launch_for w msg.
Proof.
intros M Sc Path Run Flow Fr Stack Keys Tables J Floor Ca Sender New Read.
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
unfold active_child in Ev.
assert(Ea:FLOOKUP(globals a)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact Ev).
assert(Sa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
destruct(creation_marks a stop sp fp ca sender _ Ma Sa Fa Ca Sender Flow Run)
as(x & z & At & Eq & Cx & Sx & Mark & Mem & Body & End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(creation_message_run x z ev sp fp ca sender _ Mx ltac:(rewrite G;exact Ea)
ltac:(rewrite G;exact Sa) ltac:(rewrite G;exact Fa) Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
Cx Sx Mark Mem Flow Body)as(m & site & last & Visit & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & A & B & Outside & Tail & Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold gas_cell in A,B;rewrite W in A,B,Outside.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Site.
pose proof(start_identify s w site (proj1 M) Sc Site)as ->.

assert(Keep:preserves_reservations a site bs tx msg fence first).
{ intros owns R.
refine(runtime_tables_heap_frame a site bs tx msg fence first owns R (reached_domain _ _ _ _ Next)
(reached_byte_order _ _ _ _ Next) _ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj(creation_tables a site _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next Tables Gl Low Outside)
(conj _(conj Floor(conj Cm(conj To(conj(created_key_keep a site _ _ _ _ _ _ Keep New)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact J. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Read as[Sep|R];[now left|right;exact(created_key_keep a site _ _ _ _ _ _ Keep R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.

Import ListNotations.

Theorem flow_contract_for msg input ctxt s0 k lower (d u s w last:S) ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d gc_rest2 s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
contract_for s ev msg ->executing_stack_state s ev rec ->
reached gc_rest2 s sc_call w ->evaluate(gc_rest2,s)=(v,last) ->create_flow v ->
launch_for w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run Flow.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.

destruct(contract_nonce_arm s last ev _ M (proj1(proj1 Stack)) Flow Run)as(x & y & Path & Gas & Names & Body).
destruct(contract_gas_for s x ev msg I Gas Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender &
Fr & Act & T & Addr & Key & J & Floor & Ca & New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(nonce_run x y false sender _ Mx Addr Flow Body)as(en & fin & rv & after & Site & Init & Arg & Nonce & Out & Loc & Next & Tail).
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(prelude_frame_tables x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te & Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:readable_key bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(created_key_keep x en _ _ _ _ _ _ (preserve_reservations_frame x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
destruct(indexed_nonce_reserved input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Root Visit U P Me Te Arg Read Je Floor Nonce ltac:(lia))as(Tf & Keep).
destruct(prelude_frame_tables fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf
(created_key_keep en fin _ _ _ _ _ _ Keep Ke))as(Ta & Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
refine(flow_start_for s w after _ bs pl rows n bo arr tx log builder msg fence first ev rec ca sender v
M Sc Pa Tail Flow Fr Stack _ Ta _ Floor _ _ Ka _).
- destruct(executing_scratch_ptr s ev rec Stack)as(sp & Sp & _).
pose proof(proj1 Gas)as G.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals x),G;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(nonce_keys_keep en fin sp rv Me Spe Nonce name H),(f_equal globals Init:globals en=globals x),G;reflexivity.
- rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root (reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit (proj1 journal_globals_fixed));exact Je.
- unfold has_word;rewrite Loc;exact Ca.
- unfold has_word;rewrite Loc;exact Addr.
- destruct Read as[Sep|R];[now left|right].
exact(created_key_keep fin after _ _ _ _ _ _ (preserve_reservations_frame fin after _ _ _ _ _ Out)
(created_key_keep en fin _ _ _ _ _ _ Keep R)).
Qed.

Theorem normal_contract_for msg input ctxt s0 k lower (d u s w last:S) ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d gc_rest2 s ->
evaluate(frame_dispatch_call,d)=(None,u) ->lower<=clock u ->
contract_for s ev msg ->executing_stack_state s ev rec ->
reached gc_rest2 s sc_call w ->evaluate(gc_rest2,s)=(Some(panSem.Return v),last) ->
launch_for w msg.
Proof.
intros D start U P Root Rd DRun Cut I Stack Sc Run.
exact(flow_contract_for msg input ctxt s0 k lower d u s w last ev rec _ D U P Root Rd DRun Cut I Stack Sc Run
(or_introl(ex_intro _ v eq_refl))).
Qed.

(* Only a successful CREATE tail that reaches start_child needs a key.
   Keep the frame identities and the dispatch origin for the producer. *)
Definition receipt_contract_site {F}(d u:state 64 F) anchor :=
forall (second:bool) e h ev rec w last,
let handler:=function_body(if second then guestFn_op_create2 else guestFn_op_create) in
reached frame_dispatch_call d handler e ->state_frame e=state_frame d ->
reached handler e gc_rest2 h ->qbb d ev rec h ->
reached gc_rest2 h sc_call w ->
evaluate(gc_rest2,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->
state_frame u=state_frame last ->contract_for h ev anchor.
End Qz2f88.

Module Qz2f89.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz3 Qz22b1 Qzdb Qz1bf Qzd8a Qz7e Qz5 Qz51 Qze5.
Import Qz2f88.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* Instantiate the launch proof once at the caller's message. *)
Definition creation_start_trace {F}(d u:state 64 F) (key:word 64) :=
forall anchor,receipt_contract_site d u anchor ->
exists bs tx fence first,created_key u bs tx anchor fence first key.

Definition creation_address {F}(d u:state 64 F) :=
exists child fresh m key,
active_child u child /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord fresh) /\
gas_cell u fresh 16=panSem.Word(n2w 2) /\gas_cell u child 112=panSem.Word m /\gas_cell u fresh 40=panSem.Word m /\gas_cell u m 32=panSem.Word key /\
w2n child+280<=w2n(m+n2w 32)%w /\creation_start_trace d u key.
End Qz2f89.

Module Qz2f8a.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz2245 Qz243b Qzdb Qz13d2 Qz13ce Qz1bf Qz2f82 Qz2f81 Qz113c Qz22 Qz2f7d Qz17 Qz13a3 Qz2ff Qz60f Qzf54 Qz7e Qz51 Qz96b Qz1a3 Qz5 Qz1d Qz96d.
Import Qz2f7f Qz2f83 Qz2f84 Qz2f89 Qzd8a Qz21bc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

(* A returned CALL publishes the arguments of the exact generic invocation. *)
Definition published_call {F}(d u:state 64 F)(v:N):=
exists en mid child cm,reached frame_dispatch_call d begin_generic en /\
evaluate(begin_generic,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
memory_globals u=memory_globals mid /\active_child u child /\
gas_cell u child 112=panSem.Word cm /\w2n child+280<=w2n(cm+n2w 32)%w /\
transfer_arguments en u cm /\
(forall ev rec,active_child d ev ->
FLOOKUP(globals d)(strlit "cur_cont")=Some(ValWord rec) ->
observed_equal d en ev rec /\gas_cell u ev 112=gas_cell en ev 112 /\
((v=244 \/v=250) ->quiet_roots d en u /\quiet_operand d en ev) /\
(~(v=244 \/v=250) ->paid_operand d en ev)).

(* The continuation at a successful CALL is not a creation record. *)
Definition publication_kind {F}(d u:state 64 F)(v:N):=
forall fresh,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord fresh) ->
(gas_cell u fresh 16=panSem.Word(n2w 2) ->(v=240 \/v=245) /\creation_address d u) /\
((v=240 \/v=245) ->gas_cell u fresh 16=panSem.Word(n2w 2)) /\
(~(v=240 \/v=245) ->published_call d u v).

Theorem generic_publication_kind v input ctxt s0 k lower (d s t u:S) ev rec tail root stack:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d begin_generic s ->
nested_frames root stack ((ev,rec)::tail) ->executing_stack_state s ev rec ->
placed_frame_buffer s ev ->parent_push_fits s ev ->observed_equal d s ev rec ->
(quiet_generic_arguments s \/readable_launch_rows s) ->
evaluate(begin_generic,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
lower<=clock t ->memory_globals u=memory_globals t ->~(v=240 \/v=245) ->
executing_stack_state d ev rec ->
((v=244 \/v=250) ->quiet_generic_arguments s /\quiet_path d s /\quiet_operand d s ev) ->
(~(v=244 \/v=250) ->paid_operand d s ev) ->
child_publication start d d u ev rec tail lower /\publication_kind d u v.
Proof.
intros D start U P Site At N St Pl Fits Obs Mode Run Time Eq NotCreate Entry Quiet Paid.
split;[exact(generic_child_publication input ctxt s0 k lower d s t u ev rec tail root stack D U P Site At N St Pl Fits Obs Mode Run Time Eq)|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(generic_arenas input ctxt s0 k lower s D U P Root (N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Run)))as Ga.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
destruct(generic_publication_layout input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap St Mode U P Time Run)
as(child & cr & msg & Act & C & Fc & G & L & (_ & _ & Tag & _) & (Ptr & Top & Args) & Hold & Parent & B).
intros fresh Cur;split;[intro Kind|].
2:{ split;[intro Create;contradiction|intros _].
exists s,t,child,msg;refine(conj At(conj Run(conj Eq _))).
refine(conj _ (conj _ (conj Top (conj _ _)))).
- unfold active_child;rewrite(f_equal snd Eq:globals u=globals t);exact Act.
- unfold gas_cell;rewrite(f_equal fst Eq:memory u=memory t);exact Ptr.
- unfold transfer_arguments,gas_cell;rewrite(f_equal fst Eq:memory u=memory t);exact Args.
- intros e r A R.
destruct Entry as((E & Old & _) & _).
unfold active_child in A,E;rewrite E in A;injection A as <-.
rewrite Old in R;injection R as <-;refine(conj Obs(conj _ (conj _ Paid))).
{ unfold gas_cell;rewrite(f_equal fst Eq:memory u=memory t);exact Parent. }
intro Op;destruct(Quiet Op)as(Q & Origin & Recipient);split;[|exact Recipient].
intros bs tx msg0 fence first owns Rt;unfold gas_cell;rewrite(f_equal fst Eq:memory u=memory t).
exact(Hold Q d (proj1(path_mapped _ _ _ _ M Site)) Site Origin bs tx msg0 fence first owns Rt). }
rewrite(f_equal snd Eq:globals u=globals t),C in Cur;injection Cur as <-.
unfold gas_cell in Kind,Tag;rewrite(f_equal fst Eq:memory u=memory t),Tag in Kind;discriminate Kind.
Qed.
End Qz2f8a.

Module Qz2f8b.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz1c58 Qz20a0 Qz1bf Qz250 Qz1c5 Qz1c2 Qz7f Qz1c5e Qz5 Qz1fce.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Definition accounted_bytes:list N:=buffer_or_arithmetic_bytes++[81;86;87;243;253;32;84;93;59;63;49;71].
Definition copy_bytes:list N:=[60;55;57;62;94;82;83].
Definition log_bytes:list N:=[160;161;162;163;164].
Definition launch_bytes:list N:=[240;241;242;244;245;250].
Definition unhandled_bytes:list N:=copy_bytes++log_bytes++[85;255]++launch_bytes.
Definition account_filter (i:N):=negb(List.existsb (N.eqb i)accounted_bytes).
Lemma account_filter_checked:List.filter account_filter remaining_bank_bytes=
[55;57;60;62;82;83;85;94;160;161;162;163;164;240;241;242;244;245;250;255].
Proof. rewrite remaining_bank_bytes_checked;vm_compute;reflexivity. Qed.

Lemma account_cases {F}(s y:state 64 F) j pc (op:word 8):
after_short_cases s y j ->~cleanup_step s y j ->
eval s(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection s)pc)frame_opcode_fetch=Some(ValWord(w2w op)) ->
w2n op<>243 ->w2n op<>253 ->w2n op<>32 ->~List.In(w2n op)[84;93;59;63;49;71] ->
List.In(w2n op)unhandled_bytes.
Proof.
intros ((((Ar & Ml) & _) & _) & _) NC Pc Fetch N1 N2 NK Done.
destruct Ar as[Bad|[J Na]];[contradiction|].
destruct J as[Bad|(p & b & Pos & Get & Out & N6 & N7)];[contradiction|].
rewrite Pc in Pos;injection Pos as <-;rewrite Fetch in Get;injection Get as W.
assert(E:w2n op=w2n b).
{
pose proof(w2n_lt op)as X;pose proof(w2n_lt b)as Y;change(w2n op<256)in X;change(w2n b<256)in Y.
change(dimword 64)with 18446744073709551616 in W;rewrite !N.mod_small in W by lia;exact W. }
rewrite <-E in N6,N7.
assert(Not:~List.In(w2n op)accounted_bytes).
{ unfold accounted_bytes;rewrite List.in_app_iff;intros[A|[H|[H|[H|[H|[H|[H|H]]]]]]].
- apply Na;exists pc,op;auto.
- destruct Ml as[Bad|M];[contradiction|];apply M;exists pc;split;[exact Pc|rewrite Fetch,H;reflexivity].
- exact(N6(eq_sym H)).
- exact(N7(eq_sym H)).
- exact(N1(eq_sym H)).
- exact(N2(eq_sym H)).
- exact(NK(eq_sym H)).
- exact(Done H). }
assert(K:List.In(w2n op)(List.filter account_filter remaining_bank_bytes)).
{ apply List.filter_In;split;[rewrite E;exact(outside_bank b Out)|].
unfold account_filter;apply Bool.negb_true_iff.
destruct(List.existsb _ _)eqn:B;[|reflexivity].
apply List.existsb_exists in B as(q & I & EQ);apply N.eqb_eq in EQ;subst q;contradiction. }
rewrite account_filter_checked in K.
repeat (destruct K as[H|K];[rewrite <-H;cbn;solve[repeat (first [left;reflexivity|right])]|]).
contradiction.
Qed.
End Qz2f8b.

Module Qz2f8c.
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
Import Qz11a8 Qz1 Qz1bf Qz113c Qz17 Qz90 Qz1919 Qz1197 Qz2e57 Qz1f25 Qz1cd2 Qz206e Qze5 Qz13ce Qz1403 Qz7e Qz50 Qz51 Qz3 Qz5 Qz1d Qz1f28.
Import Qzd8a Qz2ed3 Qz2e5f Qz2ee2 Qz242d Qz2ee1 Qz2f0a Qz2f0b Qze5f Qz1cd0 Qzdef Qz2480 Qz390 Qz2a5 Qz1f29 Qz1d6a Qz2ff Qz60f Qz946 Qz1a3 Qz1f24 Qz1192 Qz22 Qzdb Qzd6c Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma balance_fee_outer (s mid en:S) ev:
mapped s ->active_child s ev ->frame_record ev ->
evaluate(balance_fee,s)=(None,mid) ->state_frame en=state_frame mid ->outer_frame s en ev.
Proof.
intros M A Fr Run Eq.
refine(outer_trans s mid en ev _ (outer_data mid en ev (f_equal memory_globals Eq)(f_equal memaddrs Eq)(f_equal be Eq))).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj D(conj B(conj _ _))).
- intros key In.
refine(full_globals_sound key _ (checked_keys_sound key) balance_fee _ s mid _ (proj1 M) Run).
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
- intros a Range;refine(balance_fee_word s mid ev None a M A _ Run).
intros i L;apply(outer_disjoint ev Fr a i Range);destruct L as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.

Theorem selfbalance_light input ctxt s0 k lower (a u:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 71)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
refine(simple_dispatch_handler a u ev rec 71 (or_introl eq_refl) Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
destruct(readable_target_frame bs tx msg fence first a h ev E T)as(cm & target & Ptr & Name & Key & Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp & _ & _ & _ & _ & _ & Cap & _ & _ & _ & Fit & Top & _).
change(w2n heap_limit)with scratchStart in Cap;lia. }
refine(selfbalance_fee_body frame_dispatch_call a h t ev cm target r (qbb a ev rec)
At Mh Fr Range Ptr Name (fun x Q=>proj1(proj1(proj1(proj1 Q)))) (fun x y=>qbb_frame a x y ev rec) _ _ I Body Good).
- intros stmt x y o fuel Check Mx (Bw & Buf) Step Flow.
exact(conj(light_checked_stack_keep x y a ev rec stmt fuel o Check Mx Fr Gap Bw Step Flow)
(proj2(buffered_phrase stmt x y ev rec fuel o Check Mx Fr(conj(proj1(proj1 Bw))Buf)Step Flow))).
- intros en z v Site (mid & Fee & Eq) Arg Q Get.
pose proof(balance_fee_outer h mid en ev Mh (proj1(proj1(proj1(proj1 I)))) Fr Fee Eq)as Outer.
pose proof(outer_trans a h en ev(outer_data a h ev(f_equal memory_globals E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1(proj1 Q))))as Ae.
destruct(All)as(Dom & B & Keys & Words).
destruct(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first a en
(conj A Ix) Keys (eq_trans Ae(eq_sym A)) Dom B (fun q H=>Words q(or_introl H)))as(_ & Live & _ & Reads).
pose proof(proj2(outer_effect h en ev bs pl rows n bo arr tx log builder msg fence first
(proj1(lookup_indexes_frame a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
assert(Phase:readable_phase true en tx target).
{ destruct(readable_key_reads bs tx msg fence first en target
(readable_key_regions bs tx msg fence first h en target Pass Key) Reads)as[[L|H]|[R _]].
- left;right;exact(indexed_low_read en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Q)))as(sp & Sp & Bound & Cap).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Site Run Get)as Time.
exact(readable_account_light input ctxt s0 k en z a ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Root Site) U P Get ltac:(lia) Fr Gap Live target Phase Arg Sp Bound Cap Q).
Qed.
End Qz2f8c.

Module Qz2f8d.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz1f46 BBCall Qz207a Qz206f BBCopy Qz207d Qz200f Qz1b68 Qz242d Qzcdb Qz1f55 Qz1fc4 Qz81 Qz2070 Qz13ce Qz1bf Qz250 Qz1c5 Qz1c6 Qze5 Qz1c2 Qz7f Qz113c Qz22 Qz1192 Qz12dd Qz1f25 Qzf43 Qz869 Qzf Qz17 Qz2a3 Qz457 Qz12f3 Qz60f Qz10 Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz2f8c Qz1fcb Qz1fce Qz1d Qzc Qz1ffa Qze9 Qz2f7a Qz2dde Qz2f1d Qz2f3d Qz5f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Local Abbreviation S104:=(state 64 HostMemory.HostMemory).




Definition dispatch_ready (byte:N)(pre:S104->word 64->word 64->Prop)(start:S104) lower:=
forall head x y j,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
w2n op=byte ->forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->pre a ev rec.




Definition selfbalance_inputs(a:S104)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first,
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first /\readable_target bs tx msg fence first a ev.
End Qz2f8d.

Module Qz2f8e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.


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
Import Qzed7 Qz464 Qz1be Qz1d6c Qzd62 Qz3 Qz1 Qze5 Qz45b Qz1f25 Qz1f28 Qzf69 Qzf23 Qz1c15 Qz11da Qz17 Qzf6f Qz94d Qz11d3 Qz2ff Qz1a6 Qz1a5 Qz7e Qz50 Qz51 Qz484 Qz5 Qz1a2.
Import Qz1d6d Qzdb Qz46.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Definition light_bal_inv {F}(o:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b(x:state 64 F):=
(frame_record ev /\w2n rec+104<=w2n ev) /\qbb o ev rec x /\
linked_frame_state x ev rec bs pl rows n bo arr tx log builder msg fence first a b /\lookup_handles x bs pl rows n bo arr tx log builder msg fence first.

Lemma light_bal_pop_step_word {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b key sh q r base off:
operand_untouched ev (base+n2w off)%w ->
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->finish_or_error r ->
(qbb o ev rec t /\gas_cell t base off=gas_cell s base off) \/
exists u last,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
gas_cell u base off=gas_cell s base off /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Safe Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
destruct(dec_step body start s t key sh _ [] q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Slot:gas_cell z base off=gas_cell s base off).
{ pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
apply(proj2(operand_words s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)).
exact Safe. }
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(stack_inv_q body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(qbb_frame o z t ev rec Ft Iz)|unfold gas_cell;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj Tail Ft))]]].
exact(conj N(conj(qbb_frame o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma light_bal_pop_step {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b key sh q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->finish_or_error r ->
(qbb o ev rec t /\gas_cell t ev 112=gas_cell s ev 112) \/
exists u last,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
gas_cell u ev 112=gas_cell s ev 112 /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Site B.
refine(light_bal_pop_step_word body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_ & Top & _);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal (@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.

Lemma light_bal_mask_step_word {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b key sh es q r base off:
operand_untouched ev (base+n2w off)%w ->
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->finish_or_error r ->
exists u last,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
gas_cell u base off=gas_cell s base off /\
has_word u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Safe Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & A & L & _).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(evm_safe_callee_sound 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(masked_actual_key(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl & Mem).
assert(Slot:gas_cell z base off=gas_cell s base off).
{ apply Mem;left;pose proof(proj2 Safe);lia. }
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
assert(Iz:qbb o ev rec z).
{ apply(qbb_write s z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros x[X|[X|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "to_address_masked")es).
{ exists vs,(function_body guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|split;[exact Slot|split;[exact(has_word_set_same s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(qbb_frame o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma light_bal_mask_step {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->finish_or_error r ->
exists u last,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
gas_cell u ev 112=gas_cell s ev 112 /\
has_word u key(ev+n2w 240)%w /\locals u=locals s |+ (key,ValWord(ev+n2w 240)%w) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Site B.
refine(light_bal_mask_step_word body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh es q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_ & Top & _);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal (@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.

Lemma light_bal_inv_data {F}(o x y:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros E D B(N & Ix & LF & LH);split;[exact N|split;[exact(qbb_data o x y ev rec E Ix)|split]].
- exact(linked_frame_same_data x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E D B LF).
- exact(lookup_handles_data x y bs pl rows n bo arr tx log builder msg fence first LH E D B).
Qed.
Lemma light_bal_inv_frame {F}(o x y:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
state_frame y=state_frame x ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b y.
Proof.
intros Eq;assert(G:globals y=globals x)by exact(f_equal(@globals 64 F)Eq);assert(Mm:memory y=memory x)by exact(f_equal(@memory 64 F)Eq).
apply light_bal_inv_data;[unfold memory_globals;now rewrite G,Mm|exact(f_equal(@memaddrs 64 F)Eq)|exact(f_equal(@be 64 F)Eq)].
Qed.

Lemma light_bal_access_step_word {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b key sh es q r base off:
operand_untouched ev (base+n2w off)%w ->
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->finish_or_error r ->
(qbb o ev rec t /\gas_cell t base off=gas_cell s base off) \/
exists u last w,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
gas_cell u base off=gas_cell s base off /\
locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Safe Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N & _).
destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx;exact(light_bal_inv_data o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
assert(Slot:gas_cell z base off=gas_cell s base off).
{ refine(reader_invocation body start (fun u=>gas_cell u base off=gas_cell s base off)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site eq_refl Entry Body Fl0).
intros x y Eq _ _;unfold gas_cell;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(proj1(proj2(light_bal_inv_frame o z t ev rec bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))|unfold gas_cell;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "access_gas_cost")=Some([(strlit "addr",One)],(function_body guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(access_cost_alternatives _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w & ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in *.
assert(Mu:mapped u).
{ assert(Bind:binding_reaches s u key(strlit "access_gas_cost")es)
by(destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(binding_preserves_mapping _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(light_bal_inv_frame o z u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|exact(conj Slot(conj eq_refl(conj Tail Ft)))] ]].
Qed.

Lemma light_bal_access_step {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b key sh es q r:
mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->finish_or_error r ->
(qbb o ev rec t /\gas_cell t ev 112=gas_cell s ev 112) \/
exists u last w,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
gas_cell u ev 112=gas_cell s ev 112 /\
locals u=locals s |+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Site B.
refine(light_bal_access_step_word body start s t o ev rec bs pl rows n bo arr tx log builder msg fence first a b key sh es q r ev 112 _ M Site B).
pose proof(proj1(proj1 B))as(_ & Top & _);change scratchEnd with 2965299200 in Top.
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split;[intro Same;apply(f_equal (@w2n 64))in Same;rewrite !Off in Same by lia|rewrite Off by lia];lia.
Qed.

(* The warm call of BALANCE: the account row of the frame's linked state, rebased to the live heap pointer, takes the masked address. *)
End Qz2f8e.

Module Qz2f8f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qz18a Qz2a0 Qzd62 Qzdb Qz3 Qz1 Qzf0f Qz13d6 Qzd91 Qze5 Qz1f25 Qz1f28 Qz1f2a Qz17 Qzded Qz2e4 Qz115a Qzf17 Qz50 Qz843 Qz684 Qzd6c Qzf81 Qz5 Qz9fd Qz6b0 Qz152 Qzda Qzf80 Qz162 Qz9f7 Qze1d Qz11bb Qz4b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ListNotations.
Theorem warm_address_post_light {F}(s t o:state 64 F) ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first r hp addr ret:
w2n rec+104<=w2n ev ->frame_record ev ->qbb o ev rec s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->table_bytes r=20 ->
w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->has_word s(strlit "addr")addr ->read_indexes s bs tx ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
qbb o ev rec t /\runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr Idx Run.
pose proof(warm_address_light s t o ev rec r hp addr ret Fr N (executing_stack_floor s ev rec (proj1(proj1 Ix))) M Ev S168 Row Hp Lim Addr Ix Run)as Q.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Sup:supported_set_key tab(array_order(table_arrays_at r))(array_capacity(table_arrays_at r))addr hp(table_bytes r))by(right;rewrite Bytes;exact(conj Hi Fit)).
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
destruct(runtime_supported_set en fin bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp addr(n2w 1)rv
RMen(or_introl eq_refl)S152(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Sup Men eq_refl eq_refl eq_refl SetCall)
as(stop & target & _ & _ & _ & _ & _ & RMfin & _).
pose proof(warm_set_keeps_read_indexes en fin bs pl rows n bo arr tx log builder msg fence first(table_address r)addr(n2w 1)rv RMen
(read_indexes_state_frame s en _ _ eq_refl Idx)S152 Men eq_refl eq_refl eq_refl SetCall)as Ifn.
split;[exact(Q)|split].
- exact(runtime_msg_state_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ FrT RMfin).
- exact(read_indexes_state_frame fin t _ _ FrT Ifn).
Qed.

(* warm_after_charge keeps the stack and buffer, the runtime message tables and read indexes. *)
Theorem warm_after_post_light {F}(s t o:state 64 F) ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first r hp addr c ret:
w2n rec+104<=w2n ev ->frame_record ev ->qbb o ev rec s ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=Word(table_address r) ->gas_cell s msg 152=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->table_bytes r=20 ->
w2n heap_limit<=w2n addr ->w2n addr+20<=dimword 64 ->has_word s(strlit "addr")addr ->has_word s(strlit "c")c ->read_indexes s bs tx ->
evaluate(function_body guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->
qbb o ev rec t /\runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\read_indexes t bs tx.
Proof.
intros N Fr Ix RM M Ev S168 S152 Row Hp Al Lim Bytes Hi Fit Addr C Idx Run.
change(evaluate(Seq(If access_charge_guard call_warm_address panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence(If access_charge_guard call_warm_address panLang.Skip)_ s t ret eq_refl Run)as(u & Guard & End).
assert(EndFrame:state_frame t=state_frame u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
enough(G:qbb o ev rec u /\runtime_message_tables u bs pl rows n bo arr tx log builder msg fence first /\read_indexes u bs tx).
{ destruct G as(G1 & G2 & G3);split;[exact(qbb_frame o u t ev rec EndFrame G1)|split];
[exact(runtime_msg_state_frame u t _ _ _ _ _ _ _ _ _ _ _ _ EndFrame G2)|exact(read_indexes_state_frame u t _ _ EndFrame G3)]. }
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[access_charge_guard eval]in Guard;unfold has_word in C;rewrite C in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(returning_local_call s u None _ _ Guard)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & WCall & Inner & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(warm_address_post_light en fin o ev rec bs pl rows n bo arr tx log builder msg fence first r hp addr rv N Fr
(qbb_frame o s en ev rec eq_refl Ix)
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Ev S168 S152
(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl(read_indexes_state_frame s en _ _ eq_refl Idx)WCall)as(I1 & I2 & I3).
split;[exact(qbb_frame o fin u ev rec Inner I1)|split];
[exact(runtime_msg_state_frame fin u _ _ _ _ _ _ _ _ _ _ _ _ Inner I2)|exact(read_indexes_state_frame fin u _ _ Inner I3)].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as <-;exact(conj Ix(conj RM Idx)).
Qed.
End Qz2f8f.

Module Qz2f90.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.


Import Qzed7 Qz1d6c Qz11a8 Qzd62 Qzdff Qzdb Qz3 Qz1 Qze7e Qzd91 Qz46 Qze5 Qz93e Qz22 Qz11f8 Qz1192 Qz45b Qz45f Qz2f8e Qz2f8f Qz1f25 Qz1f28 Qz1f24 Qz1f2a Qzf23 Qz17 Qz946 Qzed6 Qz2ff Qz60f Qz7e Qz115a Qzf17 Qz684 Qz1a3 Qzd6c Qz1a70 Qz5 Qz1d6a Qz9fd Qz1d Qze1d Qz4b.
Import Qz50 Qz20d2 Qz2e58 Qz1bed Qz1cb5 Qz13d6.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

Lemma stack_qbb {F}(s t o:state 64 F) ev rec stmt fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap (Bw & Buf) Step Flow.
exact(conj(light_checked_stack_keep s t o ev rec stmt fuel r Check M Fr Gap Bw Step Flow)
(proj2(buffered_phrase stmt s t ev rec fuel r Check M Fr(conj(proj1(proj1 Bw))Buf)Step Flow))).
Qed.

Lemma framed_target_qbb {F}(o s t:state 64 F) ev rec:
state_frame t=state_frame s ->qbb o ev rec s /\gas_cell s ev 112=gas_cell o ev 112 ->
qbb o ev rec t /\gas_cell t ev 112=gas_cell o ev 112.
Proof.
intros Frame (Q & Eq);split;[exact(qbb_frame o s t ev rec Frame Q)|].
unfold gas_cell;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.

Lemma stack_target_qbb {F}(s t o:state 64 F) ev rec stmt fuel r:
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->gas_cell s ev 112=gas_cell o ev 112 ->
qbb o ev rec t /\gas_cell t ev 112=gas_cell o ev 112.
Proof.
intros Check M Fr Gap Q Run Flow Ptr.
split;[exact(stack_qbb s t o ev rec stmt fuel r Check M Fr Gap Q Run Flow)|].
destruct(target_slot s ev rec Fr Gap (proj1(proj1 Q)))as(Cls & _ & Cell).
exact(eq_trans(proj2(proj2(phrase_cell stmt s t ev rec fuel r _ _ Check M Fr Gap Cls Cell Run Flow)))Ptr).
Qed.

Lemma light_bal_warm_step {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b c:
mapped s ->light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s(strlit "c")c ->evaluate(bal_warm,s)=(None,t) ->
qbb o ev rec t /\runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first /\
read_indexes t bs tx /\locals t=locals s /\gas_cell t ev 112=gas_cell s ev 112.
Proof.
intros M(N & Ix & LF & LH)Addr C E.
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct(warm_after_post_light en z o ev rec bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv Gap Fr
(qbb_frame o s en ev rec eq_refl Ix)
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl
(read_indexes_state_frame s en _ _ eq_refl Idx)Body)as(I1 & I2 & I3).
assert(Slot:gas_cell t ev 112=gas_cell s ev 112).
{ unfold gas_cell;rewrite(f_equal memory Ft:memory t=memory z).
refine(warm_after_above en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body _ _).
change(w2n heap_limit)with scratchStart;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(qbb_frame o z t ev rec Ft I1)|split;[exact(runtime_msg_state_frame z t _ _ _ _ _ _ _ _ _ _ _ _ Ft I2)|split;[exact(read_indexes_state_frame z t _ _ Ft I3)|exact(conj Loc Slot)]]].
Qed.

Theorem account_tail_light input ctxt s0 k fb T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq bal_charge(panLang.Seq bal_warm(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
reached Qz1d.entry_call start fb h ->
light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
qbb h ev rec t /\gas_cell t ev 112=gas_cell h ev 112.
Proof.
intros D start Shape Ct Root Bh U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(light_bal_pop_step _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1 & l1 & S1 & M1 & B1 & H1 & R1 & F1)];[exact Done|apply(framed_target_qbb h l1 t ev rec F1)].
destruct(light_bal_mask_step _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & H2 & A2 & _ & R2 & F2);apply(framed_target_qbb h l2 l1 ev rec F2).
destruct(light_bal_access_step _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & H3 & Loc3 & R3 & F3)];[|apply(framed_target_qbb h l3 l2 ev rec F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
assert(Ch:checked_effects(effect_function stack_effect 2)bal_charge=true /\
keeps_local(strlit "addr")bal_charge=true /\keeps_local(strlit "c")bal_charge=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(stack_target_qbb u3 l3 h ev rec bal_charge 2 _ Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(stack_target_qbb u3 u4 h ev rec bal_charge 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4 & Slot4).
pose proof(indexed_stack_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow bal_charge u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(bal_charge,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(light_bal_warm_step u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5 & Slot5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(framed_target_qbb h last l3 ev rec Ft).
pose proof(qbb_frame h u5 en ev rec eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Key:lookup_key en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n heap_limit)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(get_account_light input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
assert(Kept:gas_cell z ev 112=gas_cell en ev 112).
{ refine(get_account_high_k input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ Root In)(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen _ _ U P Body ltac:(lia));
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(stack_target_qbb u6 last h ev rec T 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap
(qbb_frame h z u6 ev rec eq_refl Iz)Tail Lf (eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
End Qz2f90.

Module Qz2f91.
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
Import Qz1ace Qz1d6c Qz13ce Qz1bf Qze5 Qzd8a Qz113c Qz22 Qz2f90 Qz2f8e Qz1f25 Qzf23 Qz17 Qz946 Qz90 Qz11d3 Qz2ff Qz2ea9 Qz60f Qz7e Qz1a3 Qz5 Qz2e5f Qz1cd2 Qz1d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Definition account_head(a:S)(ev rec:word 64):=exists bs pl rows n bo arr tx log builder msg fence first aa ak,
linked_frame_state a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak /\
lookup_handles a bs pl rows n bo arr tx log builder msg fence first.

Lemma active_account_head (a:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
active_warm_driver bs pl rows n bo arr tx log builder msg fence first a ->
executing_stack_state a ev rec ->live_lookup_core a ->account_head a ev rec.
Proof.
intros(e & r & aa & ak & _ & _ & _ & L) St Core.
pose proof L as((E & R & _) & T & _).
pose proof St as((A & B & _) & _).
unfold active_child in E,A;rewrite A in E;injection E as <-;rewrite B in R;injection R as <-.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,aa,ak.
exact(conj L(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ T Core)).
Qed.

Theorem light_account_dispatch input ctxt s0 k lower (a u:S) ev rec op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->(op=49 \/op=63) ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
account_head a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & L & LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op simple_ops)by(destruct Which as[->| ->];cbn;tauto).
refine(simple_dispatch_handler a u ev rec op Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
assert(Bh:light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(light_bal_inv_frame h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct Which as[->| ->].
- exact(proj1(account_tail_light input ctxt s0 k _ bal_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape (proj1 account_tails_checked) Site Bh U P Body Good ltac:(lia))).
- exact(proj1(account_tail_light input ctxt s0 k _ hash_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape (proj2 account_tails_checked) Site Bh U P Body Good ltac:(lia))). }
destruct Final as((Stack & Obs) & Buf);refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
Qed.
End Qz2f91.

Module Qz2f92.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.


Import Qzed7 Qz1d6c Qzd62 Qzdff Qz3 Qz1 Qze7e Qz436 Qz46 Qz93e Qz22 Qz11f8 Qz1192 Qz45b Qz45f Qz2f90 Qz2f8e Qz1f25 Qz1f28 Qz2ed4 Qzf23 Qz17 Qz946 Qzdfe Qzed6 Qz2ff Qz60f Qz7e Qz115a Qzf17 Qz1a3 Qz5 Qz1d6a Qz1d Qz4b.
Import Qzdb.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

Theorem ext_tail_light input ctxt s0 k fb chg T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
checked_effects(effect_function stack_effect 2)chg=true ->keeps_local(strlit "addr")chg=true ->keeps_local(strlit "c")chg=true ->
storage_key_order bs tx ->
reached Qz1d.entry_call start fb h ->
light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
qbb h ev rec t /\gas_cell t ev 112=gas_cell h ev 112.
Proof.
intros D start Shape Ct Cc Ka Kc Order Root Bh Sponge U P Run Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(light_bal_pop_step _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)
as[Done|(u1 & l1 & S1 & M1 & B1 & H1 & R1 & F1)];[exact Done|apply(framed_target_qbb h l1 t ev rec F1)].
destruct(light_bal_mask_step _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & H2 & A2 & _ & R2 & F2);apply(framed_target_qbb h l2 l1 ev rec F2).
destruct(light_bal_access_step _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & H3 & Loc3 & R3 & F3)];[|apply(framed_target_qbb h l3 l2 ev rec F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(stack_target_qbb u3 l3 h ev rec chg 2 _ Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(stack_target_qbb u3 u4 h ev rec chg 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4 & Slot4).
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(light_bal_warm_step u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5 & Slot5).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(framed_target_qbb h last l3 ev rec Ft).
pose proof(qbb_frame h u5 en ev rec eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Key:lookup_key en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n heap_limit)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(light_ext_code_target input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
(Qz1a3.reached_trans _ _ _ _ _ _ Root In)U P ltac:(lia)Sponge Fr Gap Ien(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Order Kaddr Key Body)as(Iz & Kept).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(stack_target_qbb u6 last h ev rec T 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap
(qbb_frame h z u6 ev rec eq_refl Iz)Tail Lf (eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.
End Qz2f92.

Module Qz2f93.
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
Import Qz13ce Qz1d76 Qz1bf Qze5 Qz113c Qz22 Qz1ba9 Qz1c95 Qz2f91 Qz2f8e Qz1f25 Qz2f92 Qz17 Qz946 Qz90 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz2e5f Qz1cd2 Qz1d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Theorem light_size_dispatch input ctxt s0 k lower (a u:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 59)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
account_head a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & L & LH).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In 59 simple_ops)by(cbn;tauto).
refine(simple_dispatch_handler a u ev rec 59 Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good.
assert(Bh:light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(light_bal_inv_frame h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Root)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct size_checks as(Ct & Cc & Ka & Kc).
exact(proj1(ext_tail_light input ctxt s0 k _ size_charge size_tail h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D
op_extcodesize_shape Ct Cc Ka Kc Order Site Bh Floor U P Body Good ltac:(lia))). }
destruct Final as((Stack & Obs) & Buf);refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
Qed.
End Qz2f93.

Module Qz2f94.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz1ace Qz2082 Qz1f46 Qz2083 Qz206f BBCopy Qz1b68 Qzcdb Qz1f55 Qz1fc4 Qz81 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz31c Qz13c1 Qz2ce8 Qz2c7d Qz12dd Qz2f91 Qz1155 Qzf43 Qz869 Qzf Qz2a3 Qz457 Qz12f3 Qz2ea9 Qz60f Qz10 Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz115a Qz1fd4 Qze8 Qz463 Qz5 Qz2ce7 Qz2c73 Qz2d6d Qz1fcb Qz1fce Qz1d Qzc Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2dde Qz2f1d Qz2f3d Qz2084.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Definition account_lookup_core(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=49 \/w2n op=63 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->
live_lookup_core (dec_clock x).

Lemma lookup_call_part start lower:account_lookup_core start lower ->call_lookup_core start lower.
Proof.
intros C head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop.
exact(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch (or_intror(or_intror Eop))).
Qed.

Lemma account_dispatch_ready start lower byte: bb_aw_head start lower ->account_lookup_core start lower ->
(byte=49 \/byte=63) ->dispatch_ready byte account_head start lower.
Proof.
intros AWH C Which head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap.
pose proof(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch
ltac:(rewrite E;tauto))as Core.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
refine(active_account_head a ev rec bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex _).
destruct Core as(bs & tx & B & T & L & I).
exists bs,tx;exact(conj B(conj T(conj(linked_cache_frame (dec_clock x) a _ _ L eq_refl eq_refl eq_refl eq_refl)
(read_indexes_state_frame (dec_clock x) a _ _ eq_refl I)))).
Qed.
End Qz2f94.

Module Qz2f95.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz1ace Qz2082 Qz1f46 Qz2083 Qz206f BBCopy Qz1b68 Qzcdb Qz1f55 Qz1fc4 Qz81 Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz31c Qz13c1 Qz2ce8 Qz2c7d Qz12dd Qz2f91 Qz2f93 Qz1155 Qzf43 Qz869 Qzf Qz2a3 Qz457 Qz12f3 Qz2ea9 Qz60f Qz10 Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz115a Qz1fd4 Qze8 Qz463 Qz5 Qz2ce7 Qz2c73 Qz2d6d Qz1fcb Qz1fce Qz1d Qzc Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f94 Qz2dde Qz2f1d Qz2f3d Qz2084.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Definition extended_lookup_core (extra:list N)(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(List.In(w2n op)extra \/w2n op=49 \/w2n op=63 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=250) ->
live_lookup_core (dec_clock x).

Lemma lookup_account_part extra start lower:extended_lookup_core extra start lower ->account_lookup_core start lower.
Proof.
intros C head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop.
exact(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch (or_intror Eop)).
Qed.

Lemma extended_dispatch_ready extra start lower byte: bb_aw_head start lower ->extended_lookup_core extra start lower ->
List.In byte extra ->dispatch_ready byte account_head start lower.
Proof.
intros AWH C Which head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch E ev rec Ex Fr Gap.
pose proof(C head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch
ltac:(rewrite E;tauto))as Core.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
refine(active_account_head a ev rec bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex _).
destruct Core as(bs & tx & B & T & L & I).
exists bs,tx;exact(conj B(conj T(conj(linked_cache_frame (dec_clock x) a _ _ L eq_refl eq_refl eq_refl eq_refl)
(read_indexes_state_frame (dec_clock x) a _ _ eq_refl I)))).
Qed.
End Qz2f95.

Module Qz2f96.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.


Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qz1cb5 Qz1ace Qzed7 Qz1d6c Qz222e Qz21e4 Qz222d Qz1d6d Qz1d72 Qz2231 Qzd62 Qzdff Qzdb Qz3 Qz1 Qze7e Qz13d6 Qz13ce Qz436 Qzd91 Qz1bf Qz46 Qze5 Qzd8a Qz93e Qz113c Qz22 Qz11f8 Qz1192 Qz45b Qz1bed Qz45f Qz2f90 Qz2f8e Qz1f25 Qz1f28 Qz1f2a Qzf23 Qz17 Qz946 Qzed6 Qz2ff Qz2ea9 Qz60f Qz7e Qz115a Qzf17 Qz50 Qz2e67 Qz2e6a Qz684 Qz1a3 Qzd6c Qz5 Qz1d6a Qz9fd Qz1cd2 Qz1d Qz6b0 Qzd66 Qz4b.
Import Qz1d78 Qz2ed4 Qz1d76 Qz1155 Qz1157 Qz9ec Qz1ba9 Qzdfe Qz22cf.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.

Lemma framed_recipient {F}(o s t:state 64 F) ev rec msg:
state_frame t=state_frame s ->qbb o ev rec s /\gas_cell s msg 32=gas_cell o msg 32 ->
qbb o ev rec t /\gas_cell t msg 32=gas_cell o msg 32.
Proof.
intros Frame (Q & Eq);split;[exact(qbb_frame o s t ev rec Frame Q)|].
unfold gas_cell;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.

Lemma stack_recipient {F}(s t o:state 64 F) ev rec stmt fuel r msg:
w2n(msg+n2w 32)%w+8<=scratchStart ->
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->gas_cell s msg 32=gas_cell o msg 32 ->
qbb o ev rec t /\gas_cell t msg 32=gas_cell o msg 32.
Proof.
intros Low Check M Fr Gap Q Run Flow Ptr.
split;[exact(stack_qbb s t o ev rec stmt fuel r Check M Fr Gap Q Run Flow)|].
destruct(below_slot s ev rec _ Fr Gap (proj1(proj1 Q)) Low)as(Cls & _ & Cell).
exact(eq_trans(proj2(proj2(phrase_cell stmt s t ev rec fuel r _ _ Check M Fr Gap Cls Cell Run Flow)))Ptr).
Qed.

Lemma light_warm_records {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b c ck:
mapped s ->light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
linked_code_cache t tx (block_key_address bs) /\call_records s t tx msg.
Proof.
intros M(N & Ix & LF & LH)Addr C E Post.
destruct N as(Fr & _).
pose proof LF as((Act & _) & (hp & old & fresh & warm & Lay) & (fl & Rows) & Links).
pose proof Rows as(TA & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
split.
{ apply(linked_cache_state_frame z t _ _ Ft).
refine(warm_after_charge_cache en z ev bs pl rows n bo arr tx log builder msg fence first _ a (ev+n2w 240)%w c rv Fr
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (proj1(proj2 LF)))
(linked_cache_state_frame s en _ _ eq_refl (proj1(proj2(proj1 LH)))) M Act S168 S152 eq_refl eq_refl Body). }
destruct(warm_event_frame s t en z _ _ eq_refl Ft
(warm_after_event en z ev a (ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))
as[Frame|(entry & fin & ret & Start & End & T & K & V & SetCall)].
- exact(call_records_frame s t tx msg Frame).
- pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(row_binding_member _ _ _ _ (Build_record_table 152 20 24 4) Warm (or_introl eq_refl))as(pre & item & rest & Eq & ((_ & Slot) & _)).
change(gas_cell s msg 152=Word(table_address item))in Slot.
rewrite S152 in Slot;injection Slot as Same.
rewrite Same in T.
refine(call_records_set s t entry fin bs pl rows n bo arr tx log builder msg fence first hp old fresh warm item _ _ ret
Lay Post _ M Start End T K V SetCall).
right;left;rewrite Eq;apply in_elt.
Qed.

Theorem account_tail_recipient input ctxt s0 k fb T chg (ext:bool) h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[]
(panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")]
(panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")]
(panLang.Seq chg(panLang.Seq bal_warm(panLang.DecCall(if ext then strlit "code" else strlit "a")(account_lookup_shape ext)(account_lookup_name ext)[panLang.Var Local(strlit "addr")]T))))) ->
checked_effects(effect_function stack_effect 3)T=true ->
(checked_effects(effect_function stack_effect 2)chg=true /\
keeps_local(strlit "addr")chg=true /\keeps_local(strlit "c")chg=true) ->
storage_key_order bs tx ->
reached Qz1d.entry_call start fb h ->
light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
qbb h ev rec t /\gas_cell t msg 32=gas_cell h msg 32.
Proof.
intros D start Shape Ct (Cc & Ka & Kc) Order Root Bh U P Run Good Low Sponge.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(receipt_root_low h msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first.
exact(conj(proj1(proj1(proj2(proj2(proj2 Bh)))))Sponge). }
assert(Safe:operand_untouched ev (msg+n2w 32)%w).
{ pose proof(proj1(proj1 Bh))as(Floor & Top & _);change scratchEnd with 2965299200 in Top.
split;[intro Same;rewrite Same,frame_slot_offset in Below by(change(dimword 64)with 18446744073709551616;lia)|];lia. }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(light_bal_pop_step_word _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r msg 32 Safe Ms S0 Bh Run Good)
as[Done|(u1 & l1 & S1 & M1 & B1 & H1 & R1 & F1)];[exact Done|apply(framed_recipient h l1 t ev rec msg F1)].
destruct(light_bal_mask_step_word _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r msg 32 Safe Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & H2 & A2 & _ & R2 & F2);apply(framed_recipient h l2 l1 ev rec msg F2).
destruct(light_bal_access_step_word _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r msg 32 Safe Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & H3 & Loc3 & R3 & F3)];[|apply(framed_recipient h l3 l2 ev rec msg F3)].
{ exact(conj(proj1 Done)(eq_trans(proj2 Done)(eq_trans H2 H1))). }
pose proof(eq_trans H3(eq_trans H2 H1))as Slot3.
assert(A3:has_word u3(strlit "addr")(ev+n2w 240)%w).
{ unfold has_word in *;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:has_word u3(strlit "c")c)by(unfold has_word;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ exact(stack_recipient u3 l3 h ev rec chg 2 _ msg Below Cc M3 Fr Gap I3 E Lf Slot3). }
destruct(stack_recipient u3 u4 h ev rec chg 2 None msg Below Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4 & Slot4).
pose proof(indexed_stack_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(linked_phrase_flow chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:has_word u4(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:has_word u4(strlit "c")c)by(unfold has_word in *;rewrite(keeps_local_sound _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(seq_step _ h u4 l3 _ _ r S4 R4)as[(o & E5 & ->)|(u5 & E5 & S5 & R5)].
{ exfalso;exact(bal_warm_stops u4 l3 o M4 E5 Good). }
destruct(light_bal_warm_step u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5 & RM5 & Idx5 & Loc5 & _).
destruct(light_warm_records u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c (strlit "c") M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 RM5)as(Cache & Slot5 & _).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
destruct(dec_step _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(account_lookup_name ext)=Some([(strlit "addr",One)],(account_lookup_body ext,account_lookup_shape ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(account_lookup_name ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(account_lookup_name ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(framed_recipient h last l3 ev rec msg Ft).
pose proof(qbb_frame h u5 en ev rec eq_refl I5)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Key:lookup_key en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n heap_limit)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(key_facts_of_lookup en bs tx _(read_indexes_state_frame u5 en _ _ eq_refl Idx5)Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct ext.
{ assert(RmEn:=runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5).
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Root In)as Visit.
pose proof(read_indexes_state_frame u5 en _ _ eq_refl Idx5)as Reads.
pose proof(light_ext_code input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
Visit U P ltac:(lia) Sponge Fr Gap Ien RmEn Reads Order Kaddr Key Body)as Iz.
pose proof(proj1(reached_ext_records input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D
Visit U P ltac:(lia) Sponge RmEn (linked_cache_state_frame u5 en _ _ eq_refl Cache) Reads Order Kaddr
ltac:(rewrite Off;change(w2n heap_limit)with scratchStart;lia)
ltac:(rewrite Off;change(dimword 64)with 18446744073709551616;lia) Body))as Kept.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
exact(stack_recipient u6 last h ev rec T 3 r msg Below Ct(path_mapped _ _ _ _ Ms Next)Fr Gap
(qbb_frame h z u6 ev rec eq_refl Iz)Tail Lf (eq_trans Kept(eq_trans Slot5 Slot4))). }
pose proof(get_account_light input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)
_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in * end.
pose proof(account_records_effect input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ Root In) U P Body ltac:(lia) Sponge _ Kp Kb Kaddr
(runtime_msg_state_frame u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5))as Records.
pose proof(proj1(proj2 Records))as Kept.
exact(stack_recipient u6 last h ev rec T 3 r msg Below Ct(path_mapped _ _ _ _ Ms Next)Fr Gap
(qbb_frame h z u6 ev rec eq_refl Iz)Tail Lf (eq_trans Kept(eq_trans Slot5 Slot4))).
Qed.

Theorem recipient_dispatch input ctxt s0 k lower (a u:S) ev rec op
bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->(op=49 \/op=63 \/op=59) ->
eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first a ->
live_lookup_core a ->w2n sponge_frontier<=w2n bs ->gas_cell u msg 32=gas_cell a msg 32.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap (e & rr & aa & ak & _ & _ & _ & L) Core Sponge.
pose proof L as((E0 & R0 & _) & Rm & _).
pose proof St as((A & B & _) & _).
unfold active_child in E0,A;rewrite A in E0;injection E0 as <-;rewrite B in R0;injection R0 as <-.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ Rm Core)as LH.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(receipt_root_low a msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj Rm Sponge). }
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In op simple_ops)by(destruct Which as[->|[->| ->]];cbn;tauto).
destruct(below_slot a ev rec _ Fr Gap St Below)as(_ & Hand & _).
pose proof(executing_stack_floor a ev rec St)as Floor0.
refine(simple_target_cell frame_dispatch_call a a u ev rec op _ Byte (reached_root _ _) Fetch M Fr Gap Floor0 Hand _ Run).
intros h t r At E Body Good.
assert(Bh:light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(light_bal_inv_frame h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t /\gas_cell t msg 32=gas_cell h msg 32).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof Rm as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
assert(Ch:checked_effects(effect_function stack_effect 2)bal_charge=true /\
keeps_local(strlit "addr")bal_charge=true /\keeps_local(strlit "c")bal_charge=true)by(vm_compute;repeat split;reflexivity).
destruct Which as[->|[->| ->]].
- exact(account_tail_recipient input ctxt s0 k _ bal_tail bal_charge false h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_balance_shape (proj1 account_tails_checked) Ch Order Site Bh U P Body Good ltac:(lia) Sponge).
- exact(account_tail_recipient input ctxt s0 k _ hash_tail bal_charge false h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodehash_shape (proj2 account_tails_checked) Ch Order Site Bh U P Body Good ltac:(lia) Sponge).
- destruct size_checks as(Ct & Cc & Ka & Kc).
exact(account_tail_recipient input ctxt s0 k _ size_tail size_charge true h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak
D op_extcodesize_shape Ct (conj Cc(conj Ka Kc)) Order Site Bh U P Body Good ltac:(lia) Sponge). }
destruct Final as(((Stack & Obs) & Buf) & Slot).
refine(below_cell t ev rec _ _ Below Stack _).
unfold gas_cell in Slot;rewrite(f_equal memory E:memory h=memory a)in Slot.
exact Slot.
Qed.
End Qz2f96.

Module Qz2f97.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz1d81 Qz1d84 Qz1918 Qzdff Qz3 Qz1c12 Qze5 Qz113c Qz1f29 Qz45b Qz45f Qz2f90 Qz1f25 Qz1f28 Qz17 Qz2ff Qz31f Qz7e Qz461 Qz51 Qz5 Qz1d6a Qz1a2.
Import Qzdb Qz46.
Import Qz2f96 Qz1d6d Qz50 Qzed7 Qzed6.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

(* The opcode protects both the active frame's pointer and the root
   recipient, which can belong to a different message during a child call. *)
Definition copy_field (ev msg ptr:word 64) off :=
(ptr=ev /\off=112) \/ (ptr=msg /\off=32 /\w2n(msg+n2w 32)%w+8<=scratchStart).

Lemma copy_field_operand ev msg ptr off:
frame_record ev ->copy_field ev msg ptr off ->operand_untouched ev (ptr+n2w off)%w.
Proof.
intros (Floor & Top & _) Which;change scratchEnd with 2965299200 in Top.
assert(E:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)
by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct Which as[(-> & ->)|(-> & -> & Low)].
- split;[intro Same;apply(f_equal (@w2n 64))in Same;rewrite !E in Same by lia|rewrite E by lia];lia.
- split;[intro Same;rewrite Same,E in Low by lia|];lia.
Qed.
Lemma framed_copy_field {F}(o s t:state 64 F) ev rec ptr off:
state_frame t=state_frame s ->qbb o ev rec s /\gas_cell s ptr off=gas_cell o ptr off ->
qbb o ev rec t /\gas_cell t ptr off=gas_cell o ptr off.
Proof.
intros Frame (Q & Eq);split;[exact(qbb_frame o s t ev rec Frame Q)|].
unfold gas_cell;rewrite(f_equal memory Frame:memory t=memory s);exact Eq.
Qed.

Lemma stack_copy_field {F}(s t o:state 64 F) ev rec stmt fuel r msg ptr off:
copy_field ev msg ptr off ->
checked_effects(effect_function stack_effect fuel)stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->gas_cell s ptr off=gas_cell o ptr off ->
qbb o ev rec t /\gas_cell t ptr off=gas_cell o ptr off.
Proof.
intros [(-> & ->)|(-> & -> & Low)].
- exact(stack_target_qbb s t o ev rec stmt fuel r).
- exact(stack_recipient s t o ev rec stmt fuel r msg Low).
Qed.
End Qz2f97.

Module Qz2f98.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.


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
Import Qzed7 Qz464 Qz1d6c Qz1d79 Qzd62 Qz1 Qz45b Qz2f8e Qz1f25 Qz1f28 Qzf69 Qz1c15 Qz17 Qz94d Qz11d3 Qz2ff Qz1a5 Qz7e Qz50 Qz51 Qz5.
Import Qz2f90 Qz1d6d Qzdb Qze5 Qz46.
Import Qz2f97.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Lemma copy_pop_light {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b key sh q r ptr ofs:
copy_field ev msg ptr ofs ->
mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->finish_or_error r ->
(qbb o ev rec t /\gas_cell t ptr ofs=gas_cell s ptr ofs) \/
exists u last w,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
gas_cell u ptr ofs=gas_cell s ptr ofs /\locals u=locals s |+ (key,w) /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Watch Mst Site(N & Ix & LF & LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
destruct(dec_step body start s t key sh _ [] q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
assert(Slot:gas_cell z ptr ofs=gas_cell s ptr ofs).
{ pose proof Fr as(_ & Top & _);change scratchEnd with 2965299200 in Top.
apply(proj2(operand_words s ev (strlit "stack_pop") [] 1 bd ls rt r0 z eq_refl Ms Fr (proj1(proj1 LF)) Entry Body Fl0)).
exact(copy_field_operand ev msg ptr ofs Fr Watch). }
assert(Se:stack_effect(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(stack_inv_q body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)];[right|left;split;[exact(qbb_frame o z t ev rec Ft Iz)|unfold gas_cell;rewrite(f_equal memory Ft:memory t=memory z);exact Slot]].
set(u:=set_var key v(set_locals(locals s)z))in *.
assert(Bind:binding_reaches s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs & A & L & _);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:operand_binding_price(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(linked_operand_binding s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu & _ & _).
pose proof(operand_binding_lookup_handles s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last,v;split;[exact Next|split;[exact(binding_preserves_mapping _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj eq_refl(conj Tail Ft)))]]].
exact(conj N(conj(qbb_frame o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.

Lemma copy_reader_light {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b key sh f es q r ptr ofs:
copy_field ev msg ptr ofs ->
arithmetic_reader 5 f=true ->
mapped start ->reached body start(panLang.DecCall key sh f es q)s ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
evaluate(panLang.DecCall key sh f es q,s)=(r,t) ->finish_or_error r ->
(qbb o ev rec t /\gas_cell t ptr ofs=gas_cell s ptr ofs) \/
exists u last w,reached body start q u /\mapped u /\light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
gas_cell u ptr ofs=gas_cell s ptr ofs /\locals u=locals s |+ (key,w) /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Watch Ar Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.

destruct(dec_step body start s t key sh _ es q r Site E Fl)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
set(Q:=fun y:state 64 F=>light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b y /\gas_cell y ptr ofs=gas_cell s ptr ofs).
assert(T:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y Ex Dx Bx (B & P);split;[exact(light_bal_inv_data o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx B)|unfold gas_cell;rewrite(f_equal (@fst _ _) Ex:memory y=memory x);exact P]).
pose proof(reader_invocation body start Q f Ar T Mst(panLang.DecCall key sh f es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site (conj Bs eq_refl) Entry Body Fl0)as(Qz & Slot).
destruct Cases as[(v & -> & Next & last & Tail & Ft)|(tag & ex & -> & -> & Ft)].
- right;exists (set_var key v(set_locals(locals s)z)),last,v.
exact(conj Next(conj(path_mapped _ _ _ _ Mst Next)(conj(light_bal_inv_frame o z (set_var key v(set_locals(locals s)z)) ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)(conj Slot(conj eq_refl(conj Tail Ft)))))).
- left;split;[exact(qbb_frame o z t ev rec Ft (proj1(proj2 Qz)))|unfold gas_cell;rewrite(f_equal memory Ft:memory t=memory z);exact Slot].
Qed.

Theorem copy_bindings_light {F}(h t:state 64 F) q r ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b ptr ofs:
copy_field ev msg ptr ofs ->
mapped h ->light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
evaluate(copy_bindings q,h)=(r,t) ->finish_or_error r ->
(qbb h ev rec t /\gas_cell t ptr ofs=gas_cell h ptr ofs) \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
gas_cell u ptr ofs=gas_cell h ptr ofs /\has_word u(strlit "addr")(ev+n2w 240)%w /\has_word u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Watch Ms Bh Run Good.
pose proof(copy_field_operand ev msg ptr ofs (proj1(proj1 Bh)) Watch)as Safe.
set(Post:=fun t:state 64 F=> (qbb h ev rec t /\gas_cell t ptr ofs=gas_cell h ptr ofs) \/
exists u last c,reached(copy_bindings q)h q u /\mapped u /\light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b u /\
gas_cell u ptr ofs=gas_cell h ptr ofs /\has_word u(strlit "addr")(ev+n2w 240)%w /\has_word u(strlit "acc")c /\
evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
change (Post t).
assert(Back:forall x y,state_frame y=state_frame x ->Post x ->Post y).
{ intros x y Frame [Done|(u & last & c & A & M & I & Ptr & D & C & E & Eq)].
- left;exact(framed_copy_field h x y ev rec ptr ofs Frame Done).
- right;exists u,last,c;exact(conj A(conj M(conj I(conj Ptr(conj D(conj C(conj E(eq_trans Frame Eq)))))))). }
pose proof(reached_root (copy_bindings q) h)as S0.
unfold copy_bindings in S0,Run.
destruct(copy_pop_light _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S0 Bh Run Good)
as[Done|(u1 & l1 & v1 & S1 & M1 & B1 & P1 & L1 & R1 & F1)];[left;exact Done|].
apply(Back _ _ F1).
destruct(light_bal_mask_step_word _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r ptr ofs Safe Ms S1 B1 R1 Good)
as(u2 & l2 & S2 & M2 & B2 & P2 & A2 & _ & R2 & F2).
apply(Back _ _ F2).
rewrite P1 in P2.
destruct(copy_pop_light _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S2 B2 R2 Good)
as[Done|(u3 & l3 & v3 & S3 & M3 & B3 & P3 & L3 & R3 & F3)];[left;exact(conj(proj1 Done)(eq_trans (proj2 Done) P2))|].
apply(Back _ _ F3).
rewrite P2 in P3.
destruct(copy_pop_light _ h u3 l3 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S3 B3 R3 Good)
as[Done|(u4 & l4 & v4 & S4 & M4 & B4 & P4 & L4 & R4 & F4)];[left;exact(conj(proj1 Done)(eq_trans (proj2 Done) P3))|].
apply(Back _ _ F4).
rewrite P3 in P4.
destruct(copy_pop_light _ h u4 l4 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r ptr ofs Watch Ms S4 B4 R4 Good)
as[Done|(u5 & l5 & v5 & S5 & M5 & B5 & P5 & L5 & R5 & F5)];[left;exact(conj(proj1 Done)(eq_trans (proj2 Done) P4))|].
apply(Back _ _ F5).
rewrite P4 in P5.
assert(Ar6:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
destruct(copy_reader_light _ h u5 l5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "sat_word") _ _ r ptr ofs Watch Ar6 Ms S5 B5 R5 Good)
as[Done|(u6 & l6 & v6 & S6 & M6 & B6 & P6 & L6 & R6 & F6)];[left;exact(conj(proj1 Done)(eq_trans (proj2 Done) P5))|].
apply(Back _ _ F6).
rewrite P5 in P6.
assert(Ar7:arithmetic_reader 5(strlit "words_of")=true)by(vm_compute;reflexivity).
destruct(copy_reader_light _ h u6 l6 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "words_of") _ _ r ptr ofs Watch Ar7 Ms S6 B6 R6 Good)
as[Done|(u7 & l7 & v7 & S7 & M7 & B7 & P7 & L7 & R7 & F7)];[left;exact(conj(proj1 Done)(eq_trans (proj2 Done) P6))|].
apply(Back _ _ F7).
rewrite P6 in P7.
assert(Ar8:arithmetic_reader 5(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(copy_reader_light _ h u7 l7 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "extend_memory_cost1") _ _ r ptr ofs Watch Ar8 Ms S7 B7 R7 Good)
as[Done|(u8 & l8 & v8 & S8 & M8 & B8 & P8 & L8 & R8 & F8)];[left;exact(conj(proj1 Done)(eq_trans (proj2 Done) P7))|].
apply(Back _ _ F8).
rewrite P7 in P8.
destruct(light_bal_access_step_word _ h u8 l8 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r ptr ofs Safe Ms S8 B8 R8 Good)
as[Done|(u9 & l9 & v9 & S9 & M9 & B9 & P9 & L9 & R9 & F9)];[left;exact(conj(proj1 Done)(eq_trans (proj2 Done) P8))|].
apply(Back _ _ F9).
rewrite P8 in P9.
assert(Ar10:arithmetic_reader 5(strlit "add_sat")=true)by(vm_compute;reflexivity).
destruct(copy_reader_light _ h u9 l9 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ (strlit "add_sat") _ _ r ptr ofs Watch Ar10 Ms S9 B9 R9 Good)
as[Done|(u10 & l10 & v10 & S10 & M10 & B10 & P10 & L10 & R10 & F10)];[left;exact(conj(proj1 Done)(eq_trans (proj2 Done) P9))|].
apply(Back _ _ F10).
rewrite P9 in P10.
right;exists u10,l10,v9;split;[exact S10|split;[exact M10|split;[exact B10|split;[exact P10|]]]].
split.
- unfold has_word in *.
rewrite L10,L9,L8,L7,L6,L5,L4,L3.
repeat (rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|clear Ne]).
exact A2.
- split;[|exact(conj R10 eq_refl)].
unfold has_word;rewrite L10,L9,FLOOKUP_UPDATE;destruct(decide _)as[Eq|Ne];[exfalso;revert Eq;vm_compute;discriminate|].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|exfalso;exact(No eq_refl)].
Qed.
End Qz2f98.

Module Qz2f99.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d72 Qzd62 Qzdb Qz3 Qzf6c Qz1 Qzd91 Qz46 Qz113c Qz2f8e Qz2f8f Qz1f28 Qzf23 Qz11da Qz17 Qz115a Qzf17 Qz51 Qz684 Qz1a70 Qz5 Qz1d6a Qz9fd Qze1d Qz5f Qz4b.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Lemma light_copy_warm {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b c ck:
guest_arenas s ->mapped s ->light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->
has_word s(strlit "addr")(ev+n2w 240)%w ->has_word s ck c ->evaluate(warm_local ck,s)=(None,t) ->
locals t=locals s /\guest_arenas t /\(forall i,i<280 ->gas_cell t ev i=gas_cell s ev i) /\(placed_frame_buffer s ev ->placed_frame_buffer t ev) /\exists aa ak,light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first aa ak t.
Proof.
intros Arena M Live Addr C E.
destruct Live as(N & Ix & LF & LH).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
assert(Setup:message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ split;[exact Arena|split].
- destruct(executing_scratch_ptr s ev rec(proj1(proj1 Ix)))as(sp & Top & _ & Bound).
destruct(proj1 LF)as(_ & _ & _ & base & ht & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & T & Fp & _ & Le & _).
rewrite T in Top;injection Top as <-;exists fp,top;auto.
- split;[exact(proj1 LF)|split;[exact(proj2(proj2(proj2 LF)))|exists a,b;exact(proj2 LF)]]. }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(returning_local_call s t None _ _ E)as(bd & ls & sh & rv & z & (vals & Read & L & _) & Body & Ft & Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr,C;rewrite Addr,C in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(function_body guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell s ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell s msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
pose proof(proj2(proj2(proj1 LH)))as Idx.
destruct(warm_after_post_light en z o ev rec bs pl rows n bo arr tx log builder msg fence first a hp(ev+n2w 240)%w c rv Gap Fr
(qbb_frame o s en ev rec eq_refl Ix)
(runtime_msg_state_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152
(truncate_row_data s en hp a eq_refl eq_refl eq_refl Row)Hp Al Lim Bytes Hi Fit eq_refl eq_refl
(read_indexes_state_frame s en _ _ eq_refl Idx)Body)as(I1 & I2 & I3).
split;[exact Loc|].
pose proof(qbb_frame o z t ev rec Ft I1)as Jt.
pose proof(message_setup_same s en ev rec ev bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Setup)as Se.
destruct(warm_post en z ev rec bs pl rows n bo arr tx log builder msg fence first (ev+n2w 240)%w c rv Fr M Se
(lookup_handles_data s en bs pl rows n bo arr tx log builder msg fence first LH eq_refl eq_refl eq_refl) Hi Fit eq_refl eq_refl Body)as(Sz & High & Buf & Hz).
split;[exact(proj1(message_setup_same z t ev rec ev bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Ft)(f_equal (@memaddrs 64 _)Ft)(f_equal (@be 64 _)Ft) Sz))|].
split.
{ intros i Small;unfold gas_cell;rewrite(f_equal (@memory 64 _)Ft:memory t=memory z).
apply High;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;lia. }
split;[intros b0;exact(proj2 Jt)|].
destruct Sz as(_ & _ & St & _ & aa & ak & Lz).
exists aa,ak;split;[exact N|split;[exact Jt|split]].
- exact(linked_frame_transfer z t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak Ft (conj St Lz)).
- exact(lookup_handles_data z t bs pl rows n bo arr tx log builder msg fence first Hz
(f_equal (@memory_globals _)Ft)(f_equal (@memaddrs 64 _)Ft)(f_equal (@be 64 _)Ft)).
Qed.
End Qz2f99.

Module Qz2f9a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzed7 Qz1d6c Qz1d81 Qz1d72 Qzd62 Qzdff Qzdb Qz1 Qz437 Qz93e Qz22 Qz11f8 Qz45b Qz45f Qz2f90 Qz2f8e Qz1f25 Qz2f98 Qz2f99 Qz1f28 Qzf23 Qz17 Qz946 Qzed6 Qz2ff Qz60f Qz7e Qz50 Qz684 Qz1a3 Qz5 Qz1d Qz5f.
Import Qz2f97 Qz2f96.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.
Theorem copy_charge_light input ctxt s0 k q h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b ptr ofs:
copy_field ev msg ptr ofs ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(copy_prefix q)h ->
light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(copy_prefix q,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
(qbb h ev rec t /\gas_cell t ptr ofs=gas_cell h ptr ofs) \/
writer_seen (copy_prefix q) h ev(strlit "warm_after_charge") /\
(exists u last aa ak,reached(copy_prefix q)h q u /\mapped u /\guest_arenas u /\
light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak u /\
gas_cell u ptr ofs=gas_cell h ptr ofs /\has_word u(strlit "addr")(ev+n2w 240)%w /\evaluate(q,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros Watch D start Root Bh U P Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N & _).
destruct N as(Fr & Gap);pose proof(conj Fr Gap)as N.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(copy_bindings_light h t _ r ev rec bs pl rows n bo arr tx log builder msg fence first a b ptr ofs Watch Ms Bh Run0 Good)
as[Done|(u3 & l3 & c & S3 & M3 & B3 & Ptr3 & A3 & C3 & R3 & F3)];[left;exact Done|].
assert(Ch:checked_effects(effect_function stack_effect 2)copy_charge=true /\
keeps_local(strlit "addr")copy_charge=true /\keeps_local(strlit "acc")copy_charge=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_ & I3 & LF3 & LH3).
destruct Ch as(Cc & Ka & Kc).
destruct(seq_step _ h u3 l3 _ _ r S3 R3)as[(o & E & ->)|(u4 & E & S4 & R4)].
{ left;exact(framed_copy_field h l3 t ev rec ptr ofs F3 (stack_copy_field u3 l3 h ev rec copy_charge 2 _ msg ptr ofs Watch Cc M3 Fr Gap I3 E Lf Ptr3)). }
destruct(stack_copy_field u3 u4 h ev rec copy_charge 2 None msg ptr ofs Watch Cc M3 Fr Gap I3 E Logic.I Ptr3)as(I4 & Ptr4).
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
destruct(light_copy_warm u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") Arena M4
(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5 & Arena5 & High5 & Keep5 & aa & ak & B5).
pose proof B5 as(_ & I5 & (_ & RM5 & _) & ((_ & _ & Idx5) & _)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word in *;rewrite Loc5;exact A4).
right;split.
{ destruct(returning_local_call u4 u5 None _ _ E5)as(p & ls & rt & rv & z & Entry & Body & Eq & _).
exists copy_warm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;rewrite <-(f_equal (@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
assert(Keep:gas_cell u5 ptr ofs=gas_cell u4 ptr ofs).
{ destruct Watch as[(-> & ->)|(-> & -> & _)].
- exact(High5 112 ltac:(lia)).
- exact(proj1(proj2(light_warm_records u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c (strlit "acc") M4
(conj N(conj I4(conj LF4(proj2 IS4)))) A4 C4 E5 RM5))). }
exists u5,l3,aa,ak;exact(conj S5(conj M5(conj Arena5(conj B5(conj(eq_trans Keep Ptr4)(conj A5(conj R5 F3))))))).
Qed.
End Qz2f9a.

Module Qz2f9b.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzdb Qzf95 Qz46 Qz113c Qz1bb9 Qz2f8e Qz1f24 Qzf1e Qz11f6 Qz17 Qz1c0b Qz7e Qz5 Qze5f Qz1d Qz5f.
Import Qz2f97.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.
Lemma copy_expand_light {F}(start x t o:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv ptr ofs:
copy_field ev msg ptr ofs ->
let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->mapped x ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b x ->
placed_frame_buffer x ev ->guest_arenas x ->
Qz7e.entry_call x(strlit "extend_memory")args expand_body ls rt ->
evaluate(expand_body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->
light_bal_inv o ev rec bs pl rows n bo arr tx log builder msg fence first a b t /\
placed_frame_buffer t ev /\guest_arenas t /\gas_cell t ptr ofs=gas_cell x ptr ofs.
Proof.
intros Watch site Cs Root M (N & (Xx & Bf0) & (_ & Links) & Handles) Bf Ba Enter Body.
destruct N as(Fe & Gap);pose proof(conj Fe Gap)as N.
destruct(light_extend start x t o site ev rec args expand_body ls rt _ Cs Root (conj eq_refl eq_refl) M Fe Gap
(conj Xx(conj Bf Ba)) Enter Body Logic.I)as(Xt & Bt & At).
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1d.entry_call start expand_body u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz & _ & _ & Keys & Hz & Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Be & _).
assert(K:forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros k I;apply Keys;cbn in I|-*;tauto).
split.
2:{ split;[exact Bt|split;[exact At|]].
destruct Watch as[(-> & ->)|(-> & -> & Below)];[|exact(Low _ Below)].
unfold gas_cell;apply Hz;
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;
change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);
rewrite !frame_slot_offset in * by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact N|split;[exact(conj Xt Bt)|]].
- split;[split;[exact(proj1 Sz)|]|exact(lookup_handles_heap_words x t bs pl rows n bo arr tx log builder msg fence first Handles K Dom Be Low)].
apply(linked_driver_heap_words x t bs pl rows n bo arr tx log builder msg fence first ev a b Links K Dom Be Low).
intros off Cases;unfold gas_cell;apply Hz;
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;
change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);
rewrite !frame_slot_offset in * by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz2f9b.

Module Qz2f9c.
Import asm.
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
Import Qz1cb5 Qz1157 Qz1d6c Qzd62 Qz3 Qz1 Qz1d74 Qz1d75 Qz436 Qz22 Qz1192 Qz1f25 Qz1f28 Qz1155 Qz17 Qz946 Qzdfe Qz90 Qz2ff Qz60f Qz7e Qz115a Qzf17 Qz1a3 Qz1198 Qzd6c Qz5 Qz1d6a Qz1d Qz9ec Qz1a2 Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate dispatcher.
Import extra.

Import alignment.

Theorem light_ext_high input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n rec+104<=w2n ev ->qbb o ev rec ex ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
forall addr,w2n ev<=w2n addr ->memory ef addr=memory ex addr.
Proof.
intros D start At U P Time Sponge Gap Ix RM C Idx Order Addr High Fit Run addr Above.

assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
pose proof(qbb_frame o ex en ev rec eq_refl Ix)as Ien.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target)by(left;exact(conj High Fit)).
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(get_account_high_k input ctxt s0 k en z v1 addr sp lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In) RMen _ Kp Kaddr Spen ltac:(lia) ltac:(lia) U P Body ltac:(lia))as Kz.
destruct(getter_keeps_cache input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1a3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
pose proof(runtime_get_code_high en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
(proj1 Order)(proj2 Order)Me2 Sk Body2 addr ltac:(change(w2n heap_limit)with scratchStart;lia))as K2.
assert(E1:memory ef=memory last1)by exact(f_equal (@memory 64 _) Ft1).
assert(E2:memory last1=memory last2)by exact(f_equal (@memory 64 _) Ft2).
rewrite E1,E2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
rewrite evaluate_eqn in Tail2;cbn[evaluate_body]in Tail2.
repeat match type of Tail2 with context[match ?x with _ => _ end]=>destruct x end;inversion Tail2;subst;
change(memory z2 addr=memory ex addr);rewrite K2;exact Kz.
Qed.
End Qz2f9c.

Module Qz2f9d.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz1d81 Qz20c0 Qzd62 Qzdb Qz3 Qz1 Qze7e Qzf95 Qz436 Qz46 Qz22 Qz45b Qz2f8e Qz1f25 Qz2f9a Qz2f9b Qz1f28 Qz2f9c Qz2ed4 Qz17 Qz946 Qzdfe Qz2ff Qz60f Qz7e Qz50 Qz51 Qz684 Qz1a3 Qz5 Qz1d Qz1197 Qz1a2 Qz5f Qz4b.
Import Qz2f97 Qz22cf.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.
Theorem copy_lookup_light input ctxt s0 k h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qzd62.builder_region)msg fence first a b ptr ofs:
copy_field ev msg ptr ofs ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in

let fb:=function_body guestFn_op_extcodecopy in
reached Qz1d.entry_call start fb h ->
storage_key_order bs tx ->
light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->w2n sponge_frontier<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(fb,h)=(r,t) ->finish_or_error r ->lower<=clock t ->
(qbb h ev rec t /\gas_cell t ptr ofs=gas_cell h ptr ofs) \/
writer_seen fb h ev(strlit "warm_after_charge") /\writer_seen fb h ev(strlit "ext_code_of") /\
(exists u last,reached fb h copy_after_code u /\mapped u /\qbb h ev rec u /\gas_cell u ptr ofs=gas_cell h ptr ofs /\
evaluate(copy_after_code,u)=(r,last) /\state_frame t=state_frame last).
Proof.
intros Watch D start fb Root Order Bh Sponge U P Run Good Low.
pose proof Bh as(N & _).
destruct N as(Fr & Gap).
destruct(copy_charge_light input ctxt s0 k copy_after_warm h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first a b ptr ofs Watch
D Root Bh U P Run Good Low)as[Done|(Warm & x & last & a1 & b1 & S & M & Ba & Bx & Ptrx & Addr & Rx & F)].
{ left;exact Done. }
unfold copy_after_warm in S,Rx.
destruct(seq_step _ h x last _ _ r S Rx)as[(o & E & ->)|(u5 & E & S5 & R5)].
{ exfalso;exact(copy_extend_stops x last o M E Good). }
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached Qz1d.entry_call start copy_extend x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(returning_local_call x u5 None _ _ E)as(p & ls0 & rt0 & rv & y & Ent & Eval & Frame & Names).
pose proof Ent as(vs0 & _ & L0 & _).
assert(Fn0:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
destruct(copy_expand_light start x y h ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ptr ofs Watch
C Hit M Bx (proj2(proj1(proj2 Bx))) Ba Ent Eval)as(By & Bfy & Bay & Ptry).
pose proof(light_bal_inv_frame h y u5 ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:guest_arenas u5)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal (@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(buffer_data_transfer y u5 ev(f_equal (@memory_globals _)Frame)Bfy)as Buf5.
assert(A5:has_word u5(strlit "addr")(ev+n2w 240)%w)by(unfold has_word;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) S5)as M5.
destruct(dec_step _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in A5;rewrite A5 in Av;injection Av as <-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
destruct Cases as[(v & -> & Next & fin & Tail & Ft)|(tag & ex & -> & -> & Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:has_word en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(light_bal_inv_frame h u5 en ev rec bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_ & Ien & _ & (RMen & Cache & Idx) & _).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(reached_trans _ _ _ _ _ _ Root In)as HitCode.
destruct(light_ext_code_target input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
HitCode U P ltac:(lia) Sponge Fr Gap Ien RMen Idx Order Kaddr (or_introl(conj Hi Fit)) Body)as(Iz & Upper).
assert(Ptrz:gas_cell z ptr ofs=gas_cell en ptr ofs).
{ destruct Watch as[(-> & ->)|(-> & -> & _)];[exact Upper|].
exact(proj1(reached_ext_records input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _
D HitCode U P ltac:(lia) Sponge RMen Cache Idx Order Kaddr Hi Fit Body)). }
pose proof(light_ext_high input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D
HitCode U P ltac:(lia) Sponge Gap Ien RMen Cache Idx Order Kaddr Hi Fit Body)as Cells.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in * end.
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(function_body guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold gas_cell;apply Cells.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
assert(Ptr5:gas_cell u5 ptr ofs=gas_cell h ptr ofs).
{ unfold gas_cell;rewrite(f_equal memory Frame:memory u5=memory y);exact(eq_trans Ptry Ptrx). }
exists u,fin;exact(conj Next(conj(path_mapped _ _ _ _ (path_mapped _ _ _ _ Ms Root) Next)
(conj(qbb_frame h z u ev rec eq_refl Iz)(conj(eq_trans Ptrz Ptr5)(conj Tail(eq_trans F Ft)))))).
Qed.
End Qz2f9d.

Module Qz2f9e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz1d81 Qz1d84 Qz1918 Qzdff Qz3 Qz1c12 Qze5 Qz113c Qz1f29 Qz45b Qz45f Qz2f90 Qz1f25 Qz1f28 Qz17 Qz2ff Qz31f Qz7e Qz461 Qz51 Qz5 Qz1d6a Qz1a2.
Import Qzdb Qz46.
Import Qz2f97.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.
Lemma copy_buffer_light {F}(x z h:state 64 F) ev rec args p ls rt r msg ptr ofs:
copy_field ev msg ptr ofs ->
panSem.code x=guest_table ->frame_record ev ->w2n rec+104<=w2n ev ->qbb h ev rec x ->
copy_span x ev args ->
Qz7e.entry_call x(strlit "buffer_read")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->qbb h ev rec z /\gas_cell z ptr ofs=gas_cell x ptr ofs.
Proof.
intros Watch Cy Fr Gap (Bank & Buf) Span En Body Flow.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.

2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP guest_table(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(function_body guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 6)(function_body guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(buffer_read_footprint x z args p ls rt rv ev Cy En Span Buf Body)as(G & W).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
pose proof Buf as(fp & Fp & Base & Len & Cap).
destruct(executing_scratch_ptr x ev rec(proj1 Bank))as(sp & Top & _ & Bound).
destruct(proj1(proj1 Bank))as(_ & _ & _ & base & ht & cap & fp0 & top & _ & _ & _ & _ & _ & _ & _ & T & Fp0 & _ & Le & _).
rewrite T in Top;injection Top as <-;rewrite Fp0 in Fp;injection Fp as <-.
split.
2:{ unfold gas_cell;apply W;destruct Watch as[(-> & ->)|(-> & -> & Low)];[right|left;lia].
pose proof Fr as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(high_keys_banks h x z ev rec Fr Gap _ _ Bank Buf).
- intros k _;rewrite G;reflexivity.
- intros addr A;apply W;right;lia.
Qed.

Lemma copy_tail_light {F}(x z h:state 64 F) ev rec r msg ptr ofs:
copy_field ev msg ptr ofs ->
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->qbb h ev rec x ->gas_cell x ptr ofs=gas_cell h ptr ofs ->
(forall site args u,reached copy_guard x site u ->calls_here site(strlit "buffer_read")args ->
placed_frame_buffer u ev ->copy_span u ev args) ->
evaluate(copy_after_code,x)=(r,z) ->finish_or_error r ->qbb h ev rec z /\gas_cell z ptr ofs=gas_cell h ptr ofs.
Proof.
intros Watch M Fr Gap B Ptr0 Span Run Good.
assert(Lf:launch_flow r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun y:state 64 F=>qbb h ev rec y /\gas_cell y ptr ofs=gas_cell h ptr ofs).
assert(Move:forall s t,memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t)
by(intros s t E _ _ (H & Ptr);split;[exact(qbb_data h s t ev rec E H)|unfold gas_cell;rewrite(f_equal (@fst _ _) E:memory t=memory s);exact Ptr]).
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:checked_effects Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->calls_here site f args ->preserves_invocation copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At (I & Ptr) Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(copy_buffer_light u y h ev rec args p ls rt o msg ptr ofs Watch (proj1(path_mapped _ _ _ _ M At)) Fr Gap I
(Span site args u At Here (proj2 I)) Entry Body Flow)as(Q & Eq);exact(conj Q(eq_trans Eq Ptr)). }
pose proof(checked_effects_sound copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(seq_step _ x x z copy_guard copy_pc r (reached_root _ _) Run)as[(o & E & ->)|(y & E & S & R)].
- exact(Guard _ _ (reached_root _ _)(conj B Ptr0) E Lf).
- destruct(Guard _ _ (reached_root _ _)(conj B Ptr0) E Logic.I)as(Q & Ptr).
exact(stack_copy_field y z h ev rec copy_pc 3 r msg ptr ofs Watch ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M S)
Fr Gap Q R Lf Ptr).
Qed.
End Qz2f9e.

Module Qz2f9f.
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
Import BBCopy Qz20c5 Qz20c6 Qz13ce Qz1bf Qze5 Qz113c Qz22 Qz1ba9 Qz1c95 Qz2f91 Qz2f8e Qz1f25 Qz2f9d Qz2f9e Qz1f28 Qz17 Qz946 Qz90 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz2e5f Qz1cd2 Qz1d.
Import Qz3 Qz2f90 Qzdb Qz45b Qz2e6a Qz2e58 Qz13d6 Qz50.
Import Qz2da Qz436 Qz2f97 Qz1ace Qz2ea9 Qz2e67 Qzf23 Qz11d3 Qzd8a.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Theorem copy_dispatch_field input ctxt s0 k lower (a u:S) ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ptr ofs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 60)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
copy_ready a ->linked_frame_state a ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ->
lookup_handles a bs pl rows n bo arr tx log builder msg fence first ->copy_field ev msg ptr ofs ->qbb a ev rec u /\gas_cell u ptr ofs=gas_cell a ptr ofs.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready L LH Watch.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Byte:List.In 60 simple_ops)by(cbn;tauto).
assert(Handler:forall h t r,reached frame_dispatch_call a(function_body(simple_decl 60))h ->
state_frame h=state_frame a ->evaluate(function_body(simple_decl 60),h)=(r,t) ->finish_or_error r ->
qbb a ev rec t /\gas_cell t ptr ofs=gas_cell a ptr ofs).
{ intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Bh:light_bal_inv h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(light_bal_inv_frame h a h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak E
(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj L LH)))).
intros q _;rewrite(f_equal memory E:memory h=memory a);reflexivity. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Body)as Time.
assert(Final:qbb h ev rec t /\gas_cell t ptr ofs=gas_cell h ptr ofs).
{ pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(proj1(proj2 L))as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Root)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Root Bs Ts Fit ltac:(lia))as Order.
destruct(copy_lookup_light input ctxt s0 k h t r lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ptr ofs Watch
D Site Order Bh Floor U P Body Good ltac:(lia))as[Done|(Warm & Code & x & last & Visit & Mx & Ix & Ptr & Tail & Frame)].
- exact Done.
- apply(framed_copy_field h last t ev rec ptr ofs Frame).
destruct(copy_tail_light x last h ev rec r msg ptr ofs Watch Mx Fr Gap Ix Ptr
(copy_ready_span a ev rec M Fr Gap St Pb Ready h E (seen_journal_cells h ev (proj1 Mh) Warm Code) x Visit)
Tail Good)as(Q & Slot);exact(conj Q Slot). }
destruct Final as(((Stack & Obs) & Buf) & Slot);split.
2:{ unfold gas_cell;rewrite <-(f_equal memory E:memory h=memory a);exact Slot. }
refine(conj(conj Stack _)Buf).
intros q R;rewrite(Obs q R),(f_equal memory E:memory h=memory a);reflexivity.
}
split.
- refine(simple_dispatch_handler a u ev rec 60 Byte Fetch M Fr Gap St Pb _ Run).
intros h At E Mh I t r Body Good;exact(proj1(Handler h t r At E Body Good)).
- assert(Hand:handler_outside ev rec (ptr+n2w ofs)%w).
{ destruct Watch as[(-> & ->)|(-> & -> & Lo)].
- exact(proj1(proj2(target_slot a ev rec Fr Gap St))).
- exact(proj1(proj2(below_slot a ev rec _ Fr Gap St Lo))). }
refine(simple_target_cell frame_dispatch_call a a u ev rec 60 _ Byte (reached_root _ _) Fetch M Fr Gap (executing_stack_floor a ev rec St) Hand _ Run).
intros h t r At E Body Good.
destruct(Handler h t r At E Body Good)as(((Stack & Obs) & Buf) & Slot).
unfold gas_cell in Slot;rewrite <-Slot.
destruct Watch as[(-> & ->)|(-> & -> & Lo)].
+ exact(proj2(proj2(target_slot t ev rec Fr Gap Stack))).
+ exact(below_cell t ev rec _ _ Lo Stack eq_refl).
Qed.

Theorem light_copy_dispatch_target input ctxt s0 k lower (a u:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 60)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
copy_ready a ->account_head a ev rec ->qbb a ev rec u /\gas_cell u ev 112=gas_cell a ev 112.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & aa & ak & L & LH).
exact(copy_dispatch_field input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first aa ak ev 112
D U P Root Fetch Run Low St Pb Fr Gap Ready L LH (or_introl(conj eq_refl eq_refl))).
Qed.

Theorem copy_recipient_dispatch input ctxt s0 k lower (a u:S) ev rec
bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->copy_ready a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 60)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
active_warm_driver bs pl rows n bo arr tx log builder msg fence first a ->
live_lookup_core a ->w2n sponge_frontier<=w2n bs ->gas_cell u msg 32=gas_cell a msg 32.
Proof.
intros D start U P Root Ready Fetch Run Low St Pb Fr Gap (e & rr & aa & ak & _ & _ & _ & L) Core Sponge.
pose proof L as((E0 & R0 & _) & Rm & _).
pose proof St as((A & B & _) & _).
unfold active_child in E0,A;rewrite A in E0;injection E0 as <-;rewrite B in R0;injection R0 as <-.
pose proof(handles_from_core a _ _ _ _ _ _ _ _ _ _ _ _ Rm Core)as LH.
assert(Below:w2n(msg+n2w 32)%w+8<=scratchStart).
{ apply(receipt_root_low a msg);exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj Rm Sponge). }

exact(proj2(copy_dispatch_field input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first aa ak msg 32
D U P Root Fetch Run Low St Pb Fr Gap Ready L LH (or_intror(conj eq_refl(conj eq_refl Below))))).
Qed.

Theorem light_copy_dispatch input ctxt s0 k lower (a u:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(n2w 60)) ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->w2n rec+104<=w2n ev ->
copy_ready a ->account_head a ev rec ->qbb a ev rec u.
Proof.
intros D start U P Root Fetch Run Low St Pb Fr Gap Ready Head.
exact(proj1(light_copy_dispatch_target input ctxt s0 k lower a u ev rec D U P Root Fetch Run Low St Pb Fr Gap Ready Head)).
Qed.
End Qz2f9f.

Module Qz2fa0.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz81 Qz12dd Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz1fcb Qz1d Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2dde Qz2f1d Qz2f3d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz2fa0.

Module Qz2fa1.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz1ace Qz2082 Qz1f46 Qz2083 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz81 Qzd8a Qz31c Qz13c1 Qz2ce8 Qz2c7d Qz12dd Qz2e6b Qz2e66 Qzf1e Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2ce7 Qz2c73 Qz2d6d Qz1fcb Qz1d Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa0 Qz2dde Qz2f1d Qz2f3d Qz2084.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz2fa1.

Module Qz2fa2.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz81 Qz2e6c Qz12dd Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz1fcb Qz1d Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa1 Qz2dde Qz2f1d Qz2f3d.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz2fa2.

Module Qz2fa3.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz81 Qz2e6c Qz12dd Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz1fcb Qz1d Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa1 Qz2dde Qz2f1d Qz2f3d.
Import Qz2e6d Qz2fa2.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz2fa3.

Module Qz2fa4.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz1f46 BBCall Qz207a Qz206f BBCopy Qz207d Qz200f Qz1b68 Qzcdb Qz1f55 Qz1fc4 Qz81 Qz2070 Qz2e6d Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2ce8 Qz2c7d Qz12dd Qz2f9f Qz2e66 Qzf43 Qz869 Qzf Qz2a3 Qz457 Qz12f3 Qz60f Qz10 Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2ce7 Qz2c73 Qz2d6d Qz1fcb Qz1fce Qz1d Qzc Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa3 Qz2dde Qz2f1d Qz2f3d Qz2084 Qz5f.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz2fa4.

Module Qz2fa5.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz2f8b Qz1f46 BBCall Qz207a Qz206f BBCopy Qz207d Qz1b68 Qzcdb Qz1f55 Qz1fc4 Qz81 Qz2070 Qz2e6d Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz12dd Qz2e66 Qzf43 Qz869 Qzf Qz2a3 Qz457 Qz12f3 Qz60f Qz10 Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz1fcb Qz1fce Qz1d Qzc Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa4 Qz2dde Qz2f1d Qz2f3d Qz5f.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz2fa5.

Module Qz2fa6.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz2f8b Qz1f46 BBCall Qz207a Qz206f BBCopy Qz207d Qz1b68 Qzcdb Qz1f55 Qz1fc4 Qz81 Qz2070 Qz2e6d Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz12dd Qz2e66 Qzf43 Qz869 Qzf Qz2a3 Qz457 Qz12f3 Qz60f Qz10 Qz82 Qz1fed Qz1ecd Qz1b2a Qz1fd4 Qze8 Qz463 Qz2c73 Qz1fcb Qz1fce Qz1d Qzc Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa4 Qz2dde Qz2f1d Qz2f3d Qz5f.
Import Qz2ff Qz17 Qz22 Qz5 Qz7e Qz2fa5 Qz2ec7 Qz1f59 Qz200f Qz50 Qz13ce Qze5.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Definition memory_outside_range(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,launch_success_at a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,launch_success_cc a z /\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,launch_success_call a z /\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,launch_success_create a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
guest_arenas(dec_clock x) ->List.In(w2n op)(copy_bytes++log_bytes) ->~copy_ready(dec_clock x) ->banked_buffer_head start y.

Definition log_fields(s:state 64 HostMemory.HostMemory)(ev rec:word 64):=
copy_ready s ->exists l,watched_logs(state_frame s) ev rec l.
End Qz2fa6.

Module Qz2fa7.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz2f8b Qz1f46 BBCall Qz207a Qz206f BBCopy Qz207d Qz1b68 Qzcdb Qz1f55 Qz1fc4 Qz81 Qz2070 Qz2e6d Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz12dd Qz2e66 Qzf43 Qz869 Qzf Qz2a3 Qz457 Qz12f3 Qz60f Qz10 Qz82 Qz1fed Qz1ecd Qz1b2a Qz1fd4 Qze8 Qz463 Qz2c73 Qz1fcb Qz1fce Qz1d Qzc Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa4 Qz2dde Qz2f1d Qz2f3d Qz5f.
Import Qz2ff Qz17 Qz22 Qz5 Qz7e Qz2fa5 Qz2ec7 Qz1f59 Qz200f Qz50 Qz13ce Qze5.
Import Qz2fa6 Qz2ecf.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz2fa7.

Module Qz2fa8.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz2f8b Qz1f46 BBCall Qz207a Qz206f BBCopy Qz207d Qz1b68 Qzcdb Qz1f55 Qz1fc4 Qz81 Qz2070 Qz2e6d Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz12dd Qz2e66 Qzf43 Qz869 Qzf Qz2a3 Qz457 Qz12f3 Qz60f Qz10 Qz82 Qz1fed Qz1ecd Qz1b2a Qz1fd4 Qze8 Qz463 Qz2c73 Qz1fcb Qz1fce Qz1d Qzc Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa4 Qz2dde Qz2f1d Qz2f3d Qz5f.
Import Qz2ff Qz17 Qz22 Qz5 Qz7e Qz2fa5 Qz2ec7 Qz1f59 Qz200f Qz50 Qz13ce Qze5.
Import Qz2fa6 Qz2ecf.
Import Qz2fa7 Qz2e80.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz2fa8.

Module Qz2fa9.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz2f8b Qz1ace Qz2082 Qz1f46 Qz206f Qz1b68 Qzcdb Qz1fc4 Qz81 Qz2e6d Qzd8a Qz31c Qz13c1 Qz2ce8 Qz2c7d Qz12dd Qz2ecf Qz2e66 Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2ce7 Qz2c73 Qz2d6d Qz1fcb Qz1d Qz2e83 Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa5 Qz2fa6 Qz2fa8 Qz2dde Qz2f1d Qz2f3d Qz2084.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
End Qz2fa9.

Module Qz2faa.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz2f8b Qz1f46 BBCall Qz207a Qz206f BBCopy Qz207d Qz1b68 Qzcdb Qz1f55 Qz1fc4 Qz81 Qz2070 Qz2e6d Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz12dd Qz2e66 Qzf43 Qz869 Qzf Qz2a3 Qz457 Qz12f3 Qz60f Qz10 Qz82 Qz1fed Qz1ecd Qz1b2a Qz1fd4 Qze8 Qz463 Qz2c73 Qz1fcb Qz1fce Qz1d Qzc Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa4 Qz2dde Qz2f1d Qz2f3d Qz5f.
Import Qz2ff Qz17 Qz22 Qz5 Qz7e Qz2fa5 Qz2ec7 Qz1f59 Qz200f Qz50 Qz13ce Qze5.
Import Qz2fa6 Qz2ecf.
Import Qz2fa7 Qz2e80.
Import Qz2f8a.
Import Qz2f89.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.

Import Qz2fa9 Qz2e83 Qz113c Qz2f7d Qz2e3 Qz13a3 Qz1f25 Qz437 Qz200f.
Definition published_launches(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,launch_success_at a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,launch_success_cc a z /\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,launch_success_call a z /\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,launch_success_create a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
guest_arenas(dec_clock x) ->List.In(w2n op)launch_bytes ->
forall ev rec tail root stack,current_chain x ev rec tail ->executing_stack_state a ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer a ev ->
qbb a ev rec u \/child_publication start a a u ev rec tail lower /\publication_kind a u(w2n op).
End Qz2faa.

Module Qz2fab.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz1f46 Qz207e Qz2083 Qz206f Qz207d Qz207f Qz1b68 Qz2ef6 Qzcdb Qz1fc4 Qz1 Qz81 Qz14f7 Qzce6 Qz31c Qzce5 Qz12dd Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz1fcb Qz1d Qz1ffa Qze9 Qz2dde Qz1a2 Qz1fc5.
Import Qz2f1d Qz2f1e Qz2bf Qz31f Qz3 Qz50 Qz206d Qz2079 Qz200f Qz2072 Qz1f24 Qz461 Qz1bf Qz2077 Qz2070 Qz22 Qz971 Qz255 Qz17 Qz2ff Qz2081 Qz2084 Qz2ce8 Qz2d6d Qz2c7d Qz2ce7.
Import Qz2f8a.
Import Qz2f89.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qz1ba9 Qz1c95 Qz1207 Qz11d3 Qz1ace Qz2edb Qzd6c Qzf0a Qz1ad2 Qz2a3 Qzf43 Qzf Qz1c6 Qz1c5 Qz1f55 Qz10 Qzc Qz1c2 Qz1fce Qz250 BBCopy Qz7f Qz457 Qz13ce Qze5.
Import ListNotations.


Import Qz2f1f Qz2f20 Qz2f07 Qz2082 Qz13c1 Qzf6c.

Import Qz2f21.

Import Qz1f46 BBCall Qz207a Qz206f BBCopy Qz207d Qz1b68 Qzcdb Qz1f55 Qz1fc4 Qz81 Qz2070 Qz2e6d Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz12dd Qz2e66 Qzf43 Qz869 Qzf Qz2a3 Qz457 Qz12f3 Qz60f Qz10 Qz82 Qz1fed Qz1ecd Qz1b2a Qz1fd4 Qze8 Qz463 Qz2c73 Qz1fcb Qz1fce Qz1d Qzc Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa4 Qz2dde Qz2f1d Qz2f3d Qz5f.
Import Qz2ff Qz17 Qz22 Qz5 Qz7e Qz2fa5 Qz2ec7 Qz1f59 Qz50 Qz13ce Qze5.
Import Qz2fa6 Qz2ecf.
Import Qz2fa7 Qz2e80.
Import Qz2f8b Qz113c Qz2faa Qz2f7d Qz2e3 Qz13a3 Qz1f25 Qz437 Qz200f Qz96b Qz2f82 Qz946.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).




Definition paid_publications(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,launch_success_at a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,launch_success_cc a z /\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,launch_success_call a z /\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,launch_success_create a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
guest_arenas(dec_clock x) ->List.In(w2n op)[240;241;242;245] ->
forall ev rec tail root stack,current_chain x ev rec tail ->executing_stack_state a ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer a ev ->
qbb a ev rec u \/child_publication start a a u ev rec tail lower /\publication_kind a u(w2n op).
End Qz2fab.

Module Qz2fac.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz464 Qz1be Qz25b2 Qz285c Qz1be5 Qz1bbd Qzdb Qz3 Qzfc9 Qzd91 Qz46 Qze5 Qz2bf Qz1c9a Qz1f24 Qz1c15 Qz17 Qz971 Qz944 Qzed6 Qz2ff Qz16b7 Qz31f Qz461 Qz51 Qz843 Qz484 Qz255 Qz96b Qz5 Qz1a2 Qz64.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Prefix.
Context {F:Type}(o:state 64 F)(ev rec:word 64).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev).
Local Abbreviation Entry:=(rjbL o ev rec).
Local Abbreviation Inv:=(fun x=>Entry x /\parent_push_fits x ev).

Lemma entry_transfer:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Entry x ->Entry z.
Proof. intros x z E _ _;exact(rjbL_data o x z ev rec E). Qed.

Theorem light_room_suffix (e:state 64 F) stmt bnd extra special suffix:
checked_extra_effects special(effect_function bnd 5)suffix=true ->
(forall f,bnd f=true ->launch_bnd f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(member_name setup_writers f=true \/extra f=true) ->calls_here site f args ->
preserves_invocation stmt e Inv site f args) ->
(forall q,special q=true ->launch_store q=false ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
preserves_phrase stmt e Inv q) ->
preserves_phrase stmt e Inv suffix.
Proof.
intros Check Class M Writers Special.
assert(T0:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B (Base & Fits);split;[exact(entry_transfer x z E D B Base)|].
apply(fits_fields x z ev Fits);intros;unfold gas_cell;now rewrite(f_equal fst E:memory z=memory x). }
refine(checked_extra_effects_sound _ e Inv T0 _(checked_function_invocation _ _ Inv T0 bnd _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct Full as(Ix & Fits).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ga).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(conj Ix Fits)as Full.
destruct(Class f B)as[Base|[Rd|Ext]].
2:{ exact(reader_invocation _ e Inv f Rd T0 M site args Here x p ls rt r0 z At Full Enter Body Fl). }
2:{ exact(Writers site f args B(or_intror Ext)Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Boundary;rename Base into B.
unfold launch_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+ apply bool_decide_spec in Chg;split.
2:{ subst f;apply(fits_fields x z ev Fits);intros i I;unfold gas_cell.
apply(charge_gas_keeps_cell x z args p ls rt r0 ev (proj1 Mx) Ev Enter Body Fl);
intro Eq;apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
subst f;split.
* exact(banked_stack_invocation _ e o ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(buffer_arenas_stack_invocation _ e ev rec M Fr site _ args (or_intror(or_introl eq_refl)) Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(load_cell_word _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T0 x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;split.
2:{ subst f;exact(pop_keeps_room x z ev rec args p ls rt r0 Mx Fr Sx Enter Body Fl Fits). }
subst f;split.
* exact(banked_stack_invocation _ e o ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
* exact(proj2(buffer_arenas_stack_invocation _ e ev rec M Fr site _ args (or_introl eq_refl) Here x p ls rt r0 z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ apply(fits_fields x z ev Fits);intros i I;unfold gas_cell.
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev
ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_ & Mem).
apply Mem;left;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
apply(rjbL_write x z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ exact(Writers site f args Boundary (or_introl Wr) Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At Full Body Fl;destruct(launch_store q)eqn:Store.
2:{ exact(Special q Sp Store T0 x r0 z At Full Body Fl). }
destruct Full as(Ix & Fits);clear Sp;rename Store into Sp;destruct q;try discriminate Sp.
split;[exact(light_launch_store_keep x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl)|].
exact(fits_store ev rec Fr Gap x z _ _ r0 Sp (proj1(proj1(proj1(proj1 Ix)))) Body Fl Fits).
Qed.

Theorem light_room_setup (e y:state 64 F) stmt bnd extra special:
(exists k sh args suffix,stmt=DecCall k sh(strlit "stack_pop")args suffix /\

checked_extra_effects special(effect_function bnd 5)suffix=true) ->
(forall f,bnd f=true ->launch_bnd f=true \/arithmetic_reader 5 f=true \/extra f=true) ->
mapped e ->
(forall site f args,bnd f=true ->(member_name setup_writers f=true \/extra f=true) ->calls_here site f args ->
preserves_invocation stmt e Inv site f args) ->
(forall q,special q=true ->launch_store q=false ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z) ->
preserves_phrase stmt e Inv q) ->
Entry e ->evaluate(stmt,e)=(None,y) ->Inv y.
Proof.
intros (key & sh & es & tail & -> & Check) Class M Writers Special Seed Run.
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in *.
pose proof(proj1(proj1 Seed))as St.
refine(start_with_pop e y key sh es tail ev rec Entry M Fr St entry_transfer _
(light_room_suffix e stmt bnd extra special tail Check Class M Writers Special) Seed Run).
assert(Here:calls_here stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At Ix Enter Body Fl.
pose proof Ix as((Sx & Ox) & Bf & Ga).
split.
- exact(banked_stack_invocation _ e o ev rec stmt(strlit "stack_pop")es M Fr Gap eq_refl Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(buffer_arenas_stack_invocation _ e ev rec M Fr stmt _ es (or_introl eq_refl) Here x p ls rt r z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
Qed.

Theorem quiet_light_room (e y:state 64 F) f0:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e ->
(forall site f args,member_name setup_writers f=true ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e Inv site f args) ->
Entry e ->evaluate(started_prefix(function_body f0),e)=(None,y) ->Inv y.
Proof.
intros Kind M Writers.
refine(light_room_setup e y _ launch_bnd (fun _=>false) launch_store _ _ M _ _).
- destruct Kind as[->| ->];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros;now left.
- intros site f args _ [W|W];[exact(Writers site f args W)|discriminate W].
- intros;congruence.
Qed.
End Prefix.
End Qz2fac.

Module Qz2fad.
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
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import Qz25b2 Qz285d Qz1c38 Qz11a8 Qzdb Qz3 Qz1 Qz1569 Qz2070 Qz206e Qz1403 Qz13ce Qz1bf Qze5 Qz2bf Qz113c Qz1c39 Qz1c3b Qz1f25 Qz1f24 Qz2fac Qz191 Qz17 Qz971 Qz90 Qz2ff Qzf54 Qz1ca0 Qz31f Qz7e Qz461 Qz50 Qz51 Qz255 Qz96b Qz1919 Qz1a3 Qz5 Qz1d Qz1197 Qz5f.
Import Qz2f84 Qz2f7f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem launch_room_light (start e t:S) f0 ev rec ret:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=guest_table ->reached Qz1d.entry_call start(function_body f0)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(rjbL e ev rec)site f args) ->
(forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(fun x=>rjbL e ev rec x /\parent_push_fits x ev)site f args) ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body f0,e)=(Some(panSem.Return ret),t) ->
exists en mid flag,reached(function_body f0)e(function_body guestFn_generic_call)en /\
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\quiet_generic_arguments en /\
rjbL e ev rec en /\parent_push_fits en ev /\(flag=ValWord(n2w 1) ->state_frame t=state_frame mid) /\
(flag<>ValWord(n2w 1) ->bank_words e t ev rec /\placed_frame_buffer t ev).
Proof.
intros Kind Cs Root M Fe Gap Writers Rooms Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(started_parts(function_body f0))=fst(started_parts(operand_suffix op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op & Op & Args).
assert(Cut:prefix_target started_mark [] (function_body f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(function_body f0)))Qz1c39.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct(checked_call_post op _ e t ret Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & Inner & Call & Qg & One & Fp & Mp & Tail & End).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Fit: rjbL e ev rec pre /\parent_push_fits pre ev).
{ refine(quiet_light_room e ev rec Fe Gap e pre f0 Kind M _ Ie Pre).
intros site f args Wr Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Rooms site f args Wr Ne Here)].
intros x p ls rt r z At (Ix & Fits) Enter Body Fl.
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(light_extend start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(fits_extend start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix)) Enter Body Fl Fits). }
destruct Fit as(Ipre & Fpre).
assert(Fen:parent_push_fits en ev).
{ apply(fits_fields pre en ev Fpre);intros;unfold gas_cell;now rewrite(f_equal fst Data:memory pre=memory en). }
assert(Ien:rjbL e ev rec en)by exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre).
exists en,mid,flag;split;[exact Inner|split;[exact Call|split;[exact Qg|split;[exact Ien|split;[exact Fen|split;[exact One|]]]]]].
intro Rej.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof Ien as((Sen & Oen) & Ben & _).
destruct(rejected_generic_light en mid ev rec flag Men Fe Gap Sen Call Rej)as(_ & Bm).
assert(Im:bank_words e mid ev rec)by(split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]).
assert(Ipost:bank_words e post ev rec).
{ apply(bank_words_data e mid post ev rec);[|exact Im].
unfold memory_globals;rewrite(f_equal(@memory 64 _)Fp:memory post=memory mid),(f_equal(@globals 64 _)Fp:globals post=globals mid);reflexivity. }
pose proof(light_checked_stack_keep post fin e ev rec Qz1c39.after_started 1 _ started_tail_checked Mp Fe Gap Ipost Tail Logic.I)as Ifin.
destruct(rejected_generic_buffer en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call Rej)as(_ & Bmid).
assert(Bpost:buffered_stack post ev rec).
{ apply(buffered_same_data mid post ev rec);[|exact Bmid].
unfold memory_globals;rewrite(f_equal(@memory 64 _)Fp:memory post=memory mid),(f_equal(@globals 64 _)Fp:globals post=globals mid);reflexivity. }
pose proof(buffered_phrase Qz1c39.after_started post fin ev rec 1 _ started_tail_checked Mp Fe Bpost Tail Logic.I)as Bfin.
assert(Et:memory_globals t=memory_globals fin)
by(unfold memory_globals;rewrite(f_equal(@memory 64 _)End:memory t=memory fin),(f_equal(@globals 64 _)End:globals t=globals fin);reflexivity).
split;[exact(bank_words_data e fin t ev rec Et Ifin)|exact(proj2(buffered_same_data fin t ev rec Et Bfin))].
Qed.

Definition room_success {F}(s z:state 64 F) ev rec:=
exists en mid,reached frame_dispatch_call s(function_body guestFn_generic_call)en /\
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
quiet_generic_arguments en /\quiet_path s en /\quiet_operand s en ev /\qbb s ev rec en /\parent_push_fits en ev /\memory_globals z=memory_globals mid.

Theorem dispatch_room_success (start s t:S) ev rec op:
(op=244 \/op=250) ->panSem.code start=guest_table ->reached Qz1d.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w op)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call s(function_body f0)e ->reached Qz1d.entry_call start(function_body f0)e ->
state_frame e=state_frame(dispatch_entry s(n2w op)) ->
forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(rjbL e ev rec)site f args) ->
(forall e f0,(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached frame_dispatch_call s(function_body f0)e ->reached Qz1d.entry_call start(function_body f0)e ->
state_frame e=state_frame(dispatch_entry s(n2w op)) ->
(forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(fun x=>rjbL e ev rec x /\parent_push_fits x ev)site f args)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(bank_words s t ev rec /\placed_frame_buffer t ev) \/(exists z,room_success s z ev rec /\t=set_locals(locals s)z).
Proof.
intros Op Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Call.
pose proof(reached_dispatch_entry frame_dispatch_call s s t(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(dispatch_entry s(n2w op))=guest_table)by exact(proj1 M).
apply(frame_call_split s t ev rec(n2w op)(fun z=>room_success s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
destruct(launch_body_k2 op Op)as(f0 & Kind & Fb).
assert(Tr:forall h,state_frame h=state_frame(dispatch_entry s(n2w op)) ->
memory_globals h=memory_globals s /\mapped h /\executing_stack_state h ev rec /\placed_frame_buffer h ev /\guest_arenas h).
{ intros h En.
assert(MGh:memory_globals h=memory_globals s)by exact(f_equal(@memory_globals HostMemory.HostMemory)En).
split;[exact MGh|split;[change(mapped(state_frame h));rewrite En;exact M|split;[exact(executing_stack_data s h ev rec MGh Sx)|split;[exact(buffer_data_transfer s h ev MGh Bf)|]]]].
unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(call_handler_return _ s _ z op rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(launch_room_light start h t' f0 ev rec value Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)(RR h f0 Kind AtH AtG En)Sh Bh Ah HRun)
as(en & mid & flag & Inner & CallG & Qg & Ien & Fits & One & Rej).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+ right;exists rv;split;[reflexivity|].
rewrite F1 in CallG.
exists en,mid;split;[exact(reached_trans _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Qg|split]].
{ exists f0,h;exact(conj Kind(conj AtH Inner)). }
split.
{ exact(dispatched_quiet_operand op _ s h t' en ev value Op Fb Mh Fe (proj1(proj1 Sx)) MGh HRun Inner). }
split.
* destruct Ien as((St & Obs) & Buf & _).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
* split;[exact Fits|exact(f_equal (@memory_globals HostMemory.HostMemory)(eq_trans HEnd(One F1)))].
+ left.
destruct(Rej F1)as((St & Ot) & Pt).
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals HostMemory.HostMemory)HEnd).
pose proof(executing_stack_data t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(buffer_data_transfer t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(call_handler_exception _ s _ z op exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
rewrite Fb in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(launch_throw_light start h t' f0 ev rec exn Kind Cs AtG Mh Fe Gap(WW h f0 Kind AtH AtG En)Sh Bh Ah HRun)as((St & Ot) & Bt).
left.
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals HostMemory.HostMemory)HEnd).
pose proof(executing_stack_data t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(buffered_same_data t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
End Qz2fad.

Module Qz2fae.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qz3 Qzf8d Qze7e Qz2eef Qz1bf Qze5 Qz248 Qz22 Qz2ed5 Qz2ed6 Qz1f24 Qz1f2a Qz17 Qz2ff Qz60f Qz2ef0 Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1d Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Lemma read_room_anch input ctxt s0 k lower(a u e o:S) ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz7e.entry_call x f args p ls rt ->
code_read_seed(set_locals ls(dec_clock x))) ->
preserves_invocation(before_mark mark body)e(has_room o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At (Ix & Fits) Enter Body Fl.
split;[exact(light_read_anch input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qz1a3.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & target & Floor & Order & RM & Idx & Addr & Key).
destruct Enter as(vs & _ & Found & _).
assert(C:panSem.code x=guest_table)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(fits_high en z ev Fe Fits(ext_read_frame input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap (conj(proj1 Ien)(proj1(proj2 Ien))) RM Idx Order Addr Key Body)).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(price_room input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body Fits).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(price_error_free en z ex C Body).
Qed.
End Qz2fae.

Module Qz2faf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf0a Qz3 Qzf6c Qz1569 Qz2f20 Qz2f07 Qz13ce Qz1bf Qze5 Qz2bf Qz11d2 Qz2edb Qz17 Qz946 Qz971 Qz60f Qz2ef0 Qz31f Qz7e Qz461 Qz50 Qz51 Qz2fae Qz255 Qz1a3 Qz5 Qz1d Qz2077 Qz2080 Qz1ad2 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma early_handler_room input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->launch_fn op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(started_prefix(function_body f0))e(setup_prefix op)z ->inner_read_setup (setup_prefix op)z P) ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(has_room e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(handler_setup_writer f W Ne Nw)as Kind.
refine(read_room_anch input ctxt s0 k lower a u e e ev rec started_mark _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(early_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At _ Kind Here Enter).
destruct(reached_cut_call started_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qz2faf.

Module Qz2fb0.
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qz170e Qz2a0 Qzdb Qz3 Qz1 Qzf0f Qzd91 Qze5 Qz45b Qz1f25 Qz1f28 Qz1f2a Qz17 Qz90 Qz2ff Qz2e4 Qz2ef0 Qz31f Qz7e Qz50 Qz843 Qz96b Qz684 Qz5 Qz9fd Qz152 Qzda Qz162 Qz1a2 Qze1d Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem warm_address_above {F}(s t o:state 64 F) ev rec r hp addr ret:
frame_record ev ->w2n rec+104<=w2n ev ->w2n heap_limit<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->gas_cell s ev 168=Word(table_address r) ->
truncate_row s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall a,w2n ev<=w2n a ->memory t a=memory s a.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs & Ps) Run.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
pose proof(arbitrary_key_set_high en fin hp r addr(n2w 1)rv(truncate_row_data s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
intros a A;rewrite(f_equal (@memory 64 _) FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma warm_inv_above {F} root(start o:state 64 F) ev rec site args:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->Qz7e.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->
Qz7e.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->forall a,w2n ev<=w2n a ->memory z a=memory x a.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' & r0 & hp & addr & Ev' & S168 & Row & Hp & Lim & Addr & HL).
pose proof Ix as((Sx & _) & _).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as <-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(qbb_data o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(warm_address_above(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
Lemma warm_inv_fits {F} root(start o:state 64 F) ev rec site args:
mapped start ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->Qz7e.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->
Qz7e.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->parent_push_fits x ev ->parent_push_fits z ev.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl Fits.
apply(fits_high x z ev Fe Fits).
exact(warm_inv_above root start o ev rec site args M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl).
Qed.
End Qz2fb0.

Module Qz2fb1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qzdb Qz3 Qz46 Qze5 Qz45b Qz2ed6 Qz1f24 Qz2ef0 Qz7e Qz461 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Definition above_launch root (e o:S) ev rec site f args:=
forall x p ls rt r z,reached root e site x ->rjbL o ev rec x ->
Qz7e.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
rjbL o ev rec z /\forall addr,w2n ev<=w2n addr ->memory z addr=memory x addr.

Lemma above_room root (e o:S) ev rec site f args:
frame_record ev ->above_launch root e o ev rec site f args ->
preserves_invocation root e(has_room o ev rec)site f args.
Proof.
intros Fe W x p ls rt r z At (Ix & Fits) Enter Body Fl.
destruct(W x p ls rt r z At Ix Enter Body Fl)as(Iz & High).
exact(conj Iz(fits_high x z ev Fe Fits High)).
Qed.

Lemma above_target root (e o:S) ev rec site f args:
frame_record ev ->above_launch root e o ev rec site f args ->
preserves_invocation root e(launch_target o ev rec)site f args.
Proof.
intros Fe W x p ls rt r z At (Ix & Slot) Enter Body Fl.
destruct(W x p ls rt r z At Ix Enter Body Fl)as(Iz & High).
split;[exact Iz|rewrite <-Slot;unfold gas_cell;apply High].
destruct Fe as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz2fb1.

Module Qz2fb2.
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz2ee6 Qz464 Qz3 Qz1 Qze7e Qz1bf Qze5 Qz1cb3 Qz248 Qz22 Qz2ee7 Qz1f25 Qz1f28 Qz1f2a Qz17 Qz946 Qz90 Qz2ff Qz60f Qz2ef0 Qz31f Qz7e Qz461 Qz96b Qz1a3 Qz1161 Qzd6c Qz5 Qz1ab1 Qz1d6a Qz1d Qz1a2.
Import Qz2fb1.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem is_account_alive_above input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true en tx key ->has_word en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->forall a,w2n ev<=w2n a ->memory z a=memory en a.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs & Ps).
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached (function_body guestFn_is_account_alive) en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Whole B)as Tl.

pose proof(runtime_tables_data en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(get_account_optional_returns_scratch x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite (f_equal fst Data:memory last=memory u).
exact(optional_high_ga input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ At0 At) Rx Phase eq_refl Sp ltac:(lia) ltac:(lia) U P B ltac:(lia)). }
intros addr Bnd;apply High;lia.
Qed.
Lemma alive_above_anch input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz7e.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
above_launch(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(alive_inv_anch input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(is_account_alive_above input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Rp) U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec
(qbb_data o x _ ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite (proj1 Men:panSem.code x=guest_table) in Look.
exact(no_dispatch_nonfee_error(strlit "is_account_alive")ltac:(vm_compute;reflexivity) _ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End Qz2fb2.

Module Qz2fb3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2fb2 Qz2365 Qz2252 Qz1ca3 Qzf0a Qz3 Qzf6c Qz1569 Qz2f07 Qz13ce Qz1bf Qz46 Qze5 Qz2bf Qz11d2 Qz248 Qz473 Qz2ed3 Qz2edb Qz17 Qz946 Qz971 Qz2f2a Qz2f23 Qz60f Qz2ef0 Qz19d Qz31f Qz7e Qz461 Qz50 Qz51 Qz2fae Qz1a3 Qz5 Qz1d Qz2080 Qz1ad2 Qz5f Qz4b.
Import Qz2ed6 Qz1f24 Qzdb Qz2fb1.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma paid_alive_above (o:S) input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
opcode_decl 241=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w 241)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup 241)e P ->
calls_here site(strlit "is_account_alive")args ->
above_launch(before_mark funds_mark(function_body f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
refine(alive_above_anch input ctxt s0 k lower a u e o ev rec funds_mark _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }

assert(Tx:lower<=clock x).
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(paid_code_success input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call alive_clear
D U Saved (or_introl eq_refl) M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(alive_path_frame _ paid_alive_path _ _ _ (path_code _ _ (proj1 M) _ _ Rz) Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(lookup_indexes_frame z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM & _ & Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(funds_alive_operand 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) M Fe (proj1 J) site x args p ls rt At Here Enter).
Qed.

Lemma paid_alive_room input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
opcode_decl 241=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w 241)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup 241)e P ->
calls_here site(strlit "is_account_alive")args ->
preserves_invocation(before_mark funds_mark(function_body f0))e(has_room e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Here.
apply above_room;[exact Fe|].
exact(paid_alive_above e input ctxt s0 k lower a u e f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba Lay Links W1 W2 Cb Here).
Qed.

Lemma paid_handler_room input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body f0))e(has_room e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(handler_setup_writer f W Ne Nw)as Kind.
refine(read_room_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At _ Kind Here Enter).
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.

Lemma paid_handler_target (o:S) input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body f0))e(launch_target o ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(handler_setup_writer f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0 (Ix0 & Slot) Enter0 Body Fl.
assert(Result:rjbL o ev rec z0 /\gas_cell z0 ev 112=gas_cell x0 ev 112).
2:{ exact(conj(proj1 Result)(eq_trans(proj2 Result)Slot)). }
refine(light_read_anch_target input ctxt s0 k lower a u e o ev rec funds_mark _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 Ix0 Enter0 Body Fl).
intros x p ls rt At Enter.
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At _ Kind Here Enter).
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qz2fb3.

Module Qz2fb4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qz3 Qze7e Qz1bf Qze5 Qz248 Qz22 Qz2072 Qz1f2a Qz17 Qz2ff Qz2ee1 Qz60f Qz2ef0 Qz31f Qz7e Qz461 Qz1a3 Qz5 Qz1d6a Qz1d Qz1a2 Qz2fb0.
Import Qz2fb1.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).

Lemma warm_above_anch input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "warm_address")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz7e.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))) ->
above_launch(before_mark mark body)e o ev rec site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(warm_inv_anch input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
exact(warm_inv_above _ e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At
(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
Qed.
Lemma warm_room_anch input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "warm_address")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz7e.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))) ->
preserves_invocation(before_mark mark body)e(has_room o ev rec)site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds.
apply above_room;[exact Fe|].
exact(warm_above_anch input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds).
Qed.
Lemma readable_above_anch input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz7e.entry_call x(strlit "get_account")args p ls rt ->readable_rt(set_locals ls(dec_clock x))) ->
above_launch(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(readable_inv_anch input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(cut_invocation_anchor a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(readable_account_high input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Rp) RM key Kp Ka Spen ltac:(lia) ltac:(lia) U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite (proj1 Men:panSem.code x=guest_table) in Look.
exact(no_dispatch_nonfee_error(strlit "get_account")ltac:(vm_compute;reflexivity) _ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
Lemma readable_room_anch input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz7e.entry_call x(strlit "get_account")args p ls rt ->readable_rt(set_locals ls(dec_clock x))) ->
preserves_invocation(before_mark mark body)e(has_room o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds.
apply above_room;[exact Fe|].
exact(readable_above_anch input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds).
Qed.
End Qz2fb4.

Module Qz2fb5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz25b2 Qz223b Qz1ca3 Qzdb Qz3 Qze5 Qz2bf Qz248 Qz1ca7 Qz1ca5 Qz1c9a Qz1f26 Qz1f24 Qz2fac Qz17 Qz971 Qz2ff Qz48b Qz2ef0 Qz31f Qz461 Qz5 Qz1a2 Qz64.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Theorem paid_light_room {F}(e y:state 64 F) ev rec f0 bnd:
((f0=guestFn_op_call /\bnd=call_bnd) \/ (f0=guestFn_op_callcode /\bnd=cc_bnd)) ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,bnd f=true ->(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body f0))e (has_room e ev rec) site f args) ->
rjbL e ev rec e ->evaluate(before_mark funds_mark(function_body f0),e)=(None,y) ->has_room e ev rec y.
Proof.
intros Kind M Fr Gap Writers.
refine(light_room_setup e ev rec Fr Gap e y _ bnd funds_extra launch_store _ _ M _ _).
- destruct Kind as[(-> & ->)|(-> & ->)];do 4 eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity].
- intros f B;assert(C:call_bnd f=true).
{ destruct Kind as[(_ & ->)|(_ & ->)];[exact B|unfold call_bnd;rewrite B;reflexivity]. }
clear B;rename C into B;unfold call_bnd,cc_bnd in B;unfold funds_extra;rewrite !orb_true_iff in *.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto;
apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
- intros site f args B [Wr|Ext] Here;[exact(Writers site f args B(or_introl Wr)Here)|].
unfold funds_extra in Ext;rewrite !orb_true_iff in Ext.
destruct Ext as[[G|A]|C].
+ exact(Writers site f args B(or_intror(or_introl(proj1(bool_decide_spec _)G)))Here).
+ exact(Writers site f args B(or_intror(or_intror(proj1(bool_decide_spec _)A)))Here).
+ apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At (Ix & Fits) En Body Flow.
split;[exact(charge_inv_light _ e e ev rec site args M Fr Gap Here x p ls rt r0 z At Ix En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Ix))))as Ev.
destruct En as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1ca7.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A & K & Fw).
pose proof(slot3_body_keep (set_locals ls(dec_clock x)) z ev _ _ r0 (proj1 Mx) Ev A K Fw charge_cw Body)as Keep.
apply(fits_fields x z ev Fits);intros i I;unfold gas_cell;apply Keep;intros j J Eq.
apply Qz64.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;cbn in J;intuition lia.
- intros;congruence.
Qed.
End Qz2fb5.

Module Qz2fb6.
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
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import Qz2a0 Qz25b2 Qz1f44 Qz2432 Qz243b Qz285d Qz2c8 Qz1c38 Qz11a8 Qz1ca3 Qzd95 Qzdb Qz3 Qz1 Qz1569 Qz1403 Qz13ce Qze5 Qz2bf Qz248 Qz113c Qz1c39 Qz1ca7 Qz1ca9 Qz1ca5 Qz1ca6 Qz1f26 Qz1f25 Qz1f24 Qz191 Qz17 Qz971 Qz90 Qz2ff Qz2fb5 Qz2ef0 Qz31f Qz7e Qz461 Qz50 Qz51 Qz5 Qz1d Qz5f.
Import Qz2f83.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Definition paid_ready (h:S) f0 :=
forall pre u tgt, evaluate(before_mark funds_mark(function_body f0),h)=(None,pre) ->
caller_path funds_mark tgt u(function_body f0)h ->memory_globals pre=memory_globals u ->
readable_handler_rows pre u.

Theorem cc_op_room (start e t:S) ev rec ret:
panSem.code start=guest_table ->reached Qz1d.entry_call start(function_body guestFn_op_callcode)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body guestFn_op_callcode))e(has_room e ev rec)site f args) ->
paid_ready e guestFn_op_callcode ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body guestFn_op_callcode,e)=(Some(panSem.Return ret),t) ->
(bank_words e t ev rec /\placed_frame_buffer t ev) \/
(exists en mid,reached(function_body guestFn_op_callcode)e(function_body guestFn_generic_call)en /\
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\state_frame t=state_frame mid /\
has_room e ev rec en /\paid_operand e en ev /\readable_launch_rows en).
Proof.
intros Cs Root M Fe Gap Writers Ready Sx Bf Ba Run.
destruct cc_cut as(Cut0 & Sh & FT).
destruct(checked_prefix_path _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Hpre:has_room e ev rec pre).
{ refine(paid_light_room e pre ev rec guestFn_op_callcode cc_bnd (or_intror(conj eq_refl eq_refl)) M Fe Gap _ Ie Exec).
intros site f args B W Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At (Ix & Fits) Enter Body Fl.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(light_extend start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(fits_extend start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix)) Enter Body Fl Fits). }
refine(Writers site f args _ Ne Here).
rewrite !orb_true_iff;destruct W as[H|[->| ->]];try tauto;try discriminate B;vm_compute;tauto. }
destruct Hpre as(Ipre & Fpre).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(returning_sequence _ _ _ _ _ FT Bind)as(m & IfRun & TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->bank_words e t ev rec /\placed_frame_buffer t ev).
{ intros(Bm & Pm).
pose proof(light_checked_stack_keep m last e ev rec Qz1c39.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(buffered_phrase Qz1c39.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:memory_globals t=memory_globals last)by exact(f_equal(@memory_globals _)Exit).
exact(conj(bank_words_data e last t ev rec Et Bl)(proj2(buffered_same_data last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(cc_reject_light u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(paid_run cc_pay _ _ _ _ (or_introl eq_refl)(proj1 Mu)SiteB IfRun)as(en & flag & mid & Inner & MGen & Call & SFm & Sm & Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & _).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+ right;subst flag.
assert(Hs:has_word m(strlit "started")(n2w 1))by(unfold has_word;exact Sm).
pose proof(Qz1c39.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|split;[rewrite Exit,Lm;exact SFm|]]].
assert(MGp:memory_globals en=memory_globals pre)by exact(eq_trans MGen(eq_sym Data)).
split;[split;[exact Ien|]|exact(conj (paid_operand_at e u en ev 242 _ (or_intror eq_refl) M Fe (proj1(proj1 Sx)) Path Addresses) (handler_readable_launch_rows _ _ e pre u en Exec Inner Data MGp Addresses(Ready _ _ _ Exec Path Data)))].
apply(fits_fields pre en ev Fpre);intros;unfold gas_cell;now rewrite(f_equal fst MGp:memory en=memory pre).
+ left.
destruct(rejected_generic_light en mid ev rec flag Men Fe Gap Sen Call F1)as(_ & Bm).
destruct(rejected_generic_buffer en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_ & Pm).
assert(Em:memory_globals m=memory_globals mid)by exact(f_equal(@memory_globals _)SFm).
apply Tail;split.
* apply(bank_words_data e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
* exact(proj2(buffered_same_data mid m ev rec Em Pm)).
Qed.

Theorem call_op_room (start e t:S) ev rec ret:
panSem.code start=guest_table ->reached Qz1d.entry_call start(function_body guestFn_op_call)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body guestFn_op_call))e(has_room e ev rec)site f args) ->
paid_ready e guestFn_op_call ->
executing_stack_state e ev rec ->placed_frame_buffer e ev ->guest_arenas e ->
evaluate(function_body guestFn_op_call,e)=(Some(panSem.Return ret),t) ->
(bank_words e t ev rec /\placed_frame_buffer t ev) \/
(exists en mid,reached(function_body guestFn_op_call)e(function_body guestFn_generic_call)en /\
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\state_frame t=state_frame mid /\
has_room e ev rec en /\paid_operand e en ev /\readable_launch_rows en).
Proof.
intros Cs Root M Fe Gap Writers Ready Sx Bf Ba Run.
destruct call_cut as(Cut0 & Sh & FT).
destruct(checked_prefix_path _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(Hpre:has_room e ev rec pre).
{ refine(paid_light_room e pre ev rec guestFn_op_call call_bnd (or_introl(conj eq_refl eq_refl)) M Fe Gap _ Ie Exec).
intros site f args B W Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At (Ix & Fits) Enter Body Fl.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(light_extend start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap Ix Enter Body Fl)|].
exact(fits_extend start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fe Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix)) Enter Body Fl Fits). }
refine(Writers site f args _ Ne Here).
rewrite !orb_true_iff;destruct W as[H|[->| ->]];try tauto;try discriminate B;vm_compute;tauto. }
destruct Hpre as(Ipre & Fpre).
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(returning_sequence _ _ _ _ _ FT Bind)as(m & IfRun & TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->bank_words e t ev rec /\placed_frame_buffer t ev).
{ intros(Bm & Pm).
pose proof(light_checked_stack_keep m last e ev rec Qz1c39.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(buffered_phrase Qz1c39.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:memory_globals t=memory_globals last)by exact(f_equal(@memory_globals _)Exit).
exact(conj(bank_words_data e last t ev rec Et Bl)(proj2(buffered_same_data last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u check_funds)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(call_reject_light u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(paid_run call_pay _ _ _ _ (or_intror eq_refl)(proj1 Mu)SiteB IfRun)as(en & flag & mid & Inner & MGen & Call & SFm & Sm & Addresses).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & _).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+ right;subst flag.
assert(Hs:has_word m(strlit "started")(n2w 1))by(unfold has_word;exact Sm).
pose proof(Qz1c39.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|split;[rewrite Exit,Lm;exact SFm|]]].
assert(MGp:memory_globals en=memory_globals pre)by exact(eq_trans MGen(eq_sym Data)).
split;[split;[exact Ien|]|exact(conj (paid_operand_at e u en ev 241 _ (or_introl eq_refl) M Fe (proj1(proj1 Sx)) Path Addresses) (handler_readable_launch_rows _ _ e pre u en Exec Inner Data MGp Addresses(Ready _ _ _ Exec Path Data)))].
apply(fits_fields pre en ev Fpre);intros;unfold gas_cell;now rewrite(f_equal fst MGp:memory en=memory pre).
+ left.
destruct(rejected_generic_light en mid ev rec flag Men Fe Gap Sen Call F1)as(_ & Bm).
destruct(rejected_generic_buffer en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_ & Pm).
assert(Em:memory_globals m=memory_globals mid)by exact(f_equal(@memory_globals _)SFm).
apply Tail;split.
* apply(bank_words_data e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
* exact(proj2(buffered_same_data mid m ev rec Em Pm)).
Qed.
End Qz2fb6.

Module Qz2fb7.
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
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import Qz243b Qz11a8 Qz1ca3 Qz3 Qz1 Qz206e Qz1403 Qz13ce Qz1bf Qze5 Qz2bf Qz248 Qz473 Qz113c Qz1ca8 Qz1f26 Qz1f25 Qz1f24 Qz17 Qz971 Qz90 Qz2fb6 Qz2ef0 Qz31f Qz7e Qz461 Qz50 Qz51 Qz96b Qz1919 Qz1a3 Qz5 Qz1d Qz1197 Qz5f.
Import Qz2f83.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Definition paid_success (s z:S) ev rec:=
exists en mid,reached frame_dispatch_call s(function_body guestFn_generic_call)en /\
evaluate(function_body guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\
readable_launch_rows en /\paid_operand s en ev /\qbb s ev rec en /\parent_push_fits en ev /\memory_globals z=memory_globals mid.

Theorem disp_room_242 (start s t:S) ev rec:
panSem.code start=guest_table ->reached Qz1d.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 242)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
(forall e,reached frame_dispatch_call s(function_body guestFn_op_callcode)e ->reached Qz1d.entry_call start(function_body guestFn_op_callcode)e ->state_frame e=state_frame(dispatch_entry s(n2w 242)) ->
forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body guestFn_op_callcode))e(rjbL e ev rec)site f args) ->
(forall e,reached frame_dispatch_call s(function_body guestFn_op_callcode)e ->reached Qz1d.entry_call start(function_body guestFn_op_callcode)e ->state_frame e=state_frame(dispatch_entry s(n2w 242)) ->
forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body guestFn_op_callcode))e(has_room e ev rec)site f args) ->
(forall e,reached frame_dispatch_call s(function_body guestFn_op_callcode)e ->reached Qz1d.entry_call start(function_body guestFn_op_callcode)e ->state_frame e=state_frame(dispatch_entry s(n2w 242)) ->
paid_ready e guestFn_op_callcode) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(bank_words s t ev rec /\placed_frame_buffer t ev) \/(exists z,paid_success s z ev rec /\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Ready Call.
pose proof(reached_dispatch_entry frame_dispatch_call s s t(n2w 242)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w 242))(strlit "op")(n2w 242)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(dispatch_entry s(n2w 242))=guest_table)by exact(proj1 M).
assert(Op:242=241 \/242=242 \/242=244 \/242=250)by(right;left;reflexivity).
apply(frame_call_split s t ev rec(n2w 242)(fun z=>paid_success s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,state_frame h=state_frame(dispatch_entry s(n2w 242)) ->
memory_globals h=memory_globals s /\mapped h /\executing_stack_state h ev rec /\placed_frame_buffer h ev /\guest_arenas h).
{ intros h En.
assert(MGh:memory_globals h=memory_globals s)by exact(f_equal(@memory_globals _)En).
split;[exact MGh|split;[change(mapped(state_frame h));rewrite En;exact M|split;[exact(executing_stack_data s h ev rec MGh Sx)|split;[exact(buffer_data_transfer s h ev MGh Bf)|]]]].
unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(call_handler_return4 _ s _ z 242 rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
change(opcode_decl 242)with guestFn_op_callcode in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(cc_op_room start h t' ev rec value Cs AtG Mh Fe Gap(RR h AtH AtG En)(Ready h AtH AtG En)Sh Bh Ah HRun)as[(Bw & Pt)|(en & mid & Inner & CallG & SFm & (Ien & Fits) & Operand & Rows)].
+ left.
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals _)HEnd).
pose proof(executing_stack_data t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(buffer_data_transfer t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+ right;exists rv;split;[reflexivity|].
exists en,mid;split;[exact(reached_trans _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Rows|split;[exact(paid_operand_data s h en ev MGh Operand)|split]]].
* destruct Ien as((St & Obs) & Buf & _).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
* split;[exact Fits|exact(f_equal (@memory_globals _) (eq_trans HEnd SFm))].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(call_handler_exception4 _ s _ z 242 exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
change(opcode_decl 242)with guestFn_op_callcode in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(cc_throw_light start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St & Ot) & Bt).
left.
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals _)HEnd).
pose proof(executing_stack_data t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(buffered_same_data t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.

Theorem disp_room_241 (start s t:S) ev rec:
panSem.code start=guest_table ->reached Qz1d.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 241)) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
executing_stack_state s ev rec ->placed_frame_buffer s ev ->guest_arenas s ->
(forall e,reached frame_dispatch_call s(function_body guestFn_op_call)e ->reached Qz1d.entry_call start(function_body guestFn_op_call)e ->state_frame e=state_frame(dispatch_entry s(n2w 241)) ->
forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body guestFn_op_call))e(rjbL e ev rec)site f args) ->
(forall e,reached frame_dispatch_call s(function_body guestFn_op_call)e ->reached Qz1d.entry_call start(function_body guestFn_op_call)e ->state_frame e=state_frame(dispatch_entry s(n2w 241)) ->
forall site f args,(member_name setup_writers f ||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body guestFn_op_call))e(has_room e ev rec)site f args) ->
(forall e,reached frame_dispatch_call s(function_body guestFn_op_call)e ->reached Qz1d.entry_call start(function_body guestFn_op_call)e ->state_frame e=state_frame(dispatch_entry s(n2w 241)) ->
paid_ready e guestFn_op_call) ->
evaluate(frame_dispatch_call,s)=(None,t) ->
(bank_words s t ev rec /\placed_frame_buffer t ev) \/(exists z,paid_success s z ev rec /\t=set_locals(locals s)z).
Proof.
intros Cs Root Fetch M Fe Gap Sx Bf Ba WW RR Ready Call.
pose proof(reached_dispatch_entry frame_dispatch_call s s t(n2w 241)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry s(n2w 241))(strlit "op")(n2w 241)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(dispatch_entry s(n2w 241))=guest_table)by exact(proj1 M).
assert(Op:241=241 \/241=242 \/241=244 \/241=250)by(left;reflexivity).
apply(frame_call_split s t ev rec(n2w 241)(fun z=>paid_success s z ev rec)Fetch M Fe Gap);[|exact Call].
intros z r Run Fl.
assert(Tr:forall h,state_frame h=state_frame(dispatch_entry s(n2w 241)) ->
memory_globals h=memory_globals s /\mapped h /\executing_stack_state h ev rec /\placed_frame_buffer h ev /\guest_arenas h).
{ intros h En.
assert(MGh:memory_globals h=memory_globals s)by exact(f_equal(@memory_globals _)En).
split;[exact MGh|split;[change(mapped(state_frame h));rewrite En;exact M|split;[exact(executing_stack_data s h ev rec MGh Sx)|split;[exact(buffer_data_transfer s h ev MGh Bf)|]]]].
unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd MGh:globals h=globals s);exact Ba. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Fl.
- destruct(call_handler_return4 _ s _ z 241 rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
change(opcode_decl 241)with guestFn_op_call in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(call_op_room start h t' ev rec value Cs AtG Mh Fe Gap(RR h AtH AtG En)(Ready h AtH AtG En)Sh Bh Ah HRun)as[(Bw & Pt)|(en & mid & Inner & CallG & SFm & (Ien & Fits) & Operand & Rows)].
+ left.
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals _)HEnd).
pose proof(executing_stack_data t' z ev rec MGz(proj1 Bw))as Sz.
split;[split;[exact Sz|]|split;[exact(proj1 Sz)|exact(buffer_data_transfer t' z ev MGz Pt)]].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(proj2 Bw a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
+ right;exists rv;split;[reflexivity|].
exists en,mid;split;[exact(reached_trans _ _ _ _ _ _ AtH Inner)|].
split;[exact CallG|split;[exact Rows|split;[exact(paid_operand_data s h en ev MGh Operand)|split]]].
* destruct Ien as((St & Obs) & Buf & _).
split;[split;[exact St|]|exact Buf].
intros p Watch;rewrite(Obs p Watch),(f_equal fst MGh:memory h=memory s);reflexivity.
* split;[exact Fits|exact(f_equal (@memory_globals _) (eq_trans HEnd SFm))].
- change(tag=strlit "EvmErr")in Fl;subst tag.
destruct(call_handler_exception4 _ s _ z 241 exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
change(opcode_decl 241)with guestFn_op_call in AtH,HRun.
pose proof(reached_trans _ _ _ _ _ _ Root AtH)as AtG.
destruct(Tr h En)as(MGh & Mh & Sh & Bh & Ah).
destruct(call_throw_light start h t' ev rec exn Cs AtG Mh Fe Gap(WW h AtH AtG En)Sh Bh Ah HRun)as((St & Ot) & Bt).
left.
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals _)HEnd).
pose proof(executing_stack_data t' z ev rec MGz St)as Sz.
split;[split;[exact Sz|]|exact(buffered_same_data t' z ev rec MGz Bt)].
intros a A;rewrite(f_equal fst MGz:memory z=memory t'),(Ot a A);exact(f_equal(fun m=>m a)(f_equal fst MGh)).
Qed.
End Qz2fb7.

Module Qz2fb8.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz1f46 Qz207e Qz2083 Qz206f Qz207d Qz207f Qz1b68 Qz2ef6 Qzcdb Qz1fc4 Qz1 Qz81 Qz14f7 Qzce6 Qz31c Qzce5 Qz12dd Qz869 Qz12f3 Qz60f Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz1fd4 Qze8 Qz463 Qz5 Qz2c73 Qz1fcb Qz1d Qz1ffa Qze9 Qz2dde Qz1a2 Qz1fc5.
Import Qz2f1d Qz2f1e Qz2bf Qz31f Qz3 Qz50 Qz206d Qz2079 Qz200f Qz2072 Qz1f24 Qz461 Qz1bf Qz2077 Qz2070 Qz22 Qz971 Qz255 Qz17 Qz2ff Qz2081 Qz2084 Qz2ce8 Qz2d6d Qz2c7d Qz2ce7.
Import Qz2fab Qz2fad Qz2faf Qz2ef0 Qz2fb0 Qz1f2a.
Import Qz2f8a.
Import Qz2f89.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import Qz1ba9 Qz1c95 Qz1207 Qz11d3 Qz1ace Qz2edb Qzd6c Qzf0a Qz1ad2 Qz2a3 Qzf43 Qzf Qz1c6 Qz1c5 Qz1f55 Qz10 Qzc Qz1c2 Qz1fce Qz250 BBCopy Qz7f Qz457 Qz13ce Qze5.
Import ListNotations.


Import Qz2f1f Qz2f20 Qz2f07 Qz2082 Qz13c1 Qzf6c.

Import Qz2f21.

Import Qz1f46 BBCall Qz207a Qz206f BBCopy Qz207d Qz1b68 Qzcdb Qz1f55 Qz1fc4 Qz81 Qz2070 Qz2e6d Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz12dd Qz2e66 Qzf43 Qz869 Qzf Qz2a3 Qz457 Qz12f3 Qz60f Qz10 Qz82 Qz1fed Qz1ecd Qz1b2a Qz1fd4 Qze8 Qz463 Qz2c73 Qz1fcb Qz1fce Qz1d Qzc Qz1ffa Qze9 Qz2f7a Qz2f8d Qz2f95 Qz2fa4 Qz2dde Qz2f1d Qz2f3d Qz5f.
Import Qz2ff Qz17 Qz22 Qz5 Qz7e Qz2fa5 Qz2ec7 Qz1f59 Qz50 Qz13ce Qze5.
Import Qz2fa6 Qz2ecf.
Import Qz2fa7 Qz2e80.
Import Qz2f8b Qz113c Qz2faa Qz2f7d Qz2e3 Qz13a3 Qz1f25 Qz437 Qz200f Qz96b Qz2f82 Qz946.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz207a BBCall Qz248 Qz1ca3 Qz2f22 Qz2f08 Qz2f23.
Import Qz2f24 Qz2f26.
Import Qz1f2a Qz2f28 Qz2257.
Import Qz2f29 Qz2f2b.
Import Qz2f31 Qz2f30 Qz2252 Qz473 Qzd8a Qz1192.
Import Qz2ee1 Qz2f0f Qz21c8 Qz242d Qzdb Qzf17.
Import Qz2f3c Qz2f32 Qz21c2.

Import Qz2ea9.
(* The current block and transaction globals determine all three lookup
   indexes. The message and the builder may have different witnesses. *)
Import Qz1403 Qz2f3d Qz2fb3 Qz2fb4 Qz2fb6 Qz2fb7 Qz243b.
Definition creation_publications(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,launch_success_at a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,launch_success_cc a z /\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,launch_success_call a z /\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,launch_success_create a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
guest_arenas(dec_clock x) ->List.In(w2n op)[240;245] ->
forall ev rec tail root stack,current_chain x ev rec tail ->executing_stack_state a ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer a ev ->
qbb a ev rec u \/child_publication start a a u ev rec tail lower /\creation_address a u.

Definition paid_funds_at(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,launch_success_at a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,launch_success_cc a z /\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,launch_success_call a z /\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,launch_success_create a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
guest_arenas(dec_clock x) ->List.In(w2n op)[241;242] ->
forall ev rec tail root stack,current_chain x ev rec tail ->executing_stack_state a ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer a ev ->
forall h, reached frame_dispatch_call a(function_body(opcode_decl(w2n op)))h ->
state_frame h=state_frame(dispatch_entry a(n2w(w2n op))) ->
Qz2fb6.paid_ready h (opcode_decl(w2n op)).

Theorem publish_paid_calls input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
call_lookup_core start lower ->bb_aw_head start lower ->selected_paid_targets start lower ->
paid_funds_at start lower ->creation_publications start lower ->paid_publications start lower.
Proof.
intros D start U P B AWH GS Ready Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qz22.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
destruct(classic(List.In(w2n op)[241;242]))as[Two|No].
2:{ assert(Cr:List.In(w2n op)[240;245])by(cbn[List.In]in I,No|-*;tauto).
destruct(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena Cr ev rec tail root stack Chain Ex Nest Pb)as[Keep|Pub].
- left;exact Keep.
- right;split;[exact(proj1 Pub)|intros fresh Cur;split].
+ intro Tag;split;[|exact(proj2 Pub)];destruct Cr as[Eq|[Eq|[]]];[left|right];symmetry;exact Eq.
+ split.
2:{ intro Other;exfalso;apply Other;destruct Cr as[Eq|[Eq|[]]];[left|right];symmetry;exact Eq. }
intros _;destruct(proj2 Pub)as(ch & cr & cm & key & _ & C & Tag & _).
rewrite Cur in C;injection C as <-;exact Tag. }
pose proof(Ready head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena Two ev rec tail root stack Chain Ex Nest Pb)as Fund.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Skip:~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[K V];exact(NCp(conj(or_intror K)V))).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Use:(bank_words a u ev rec /\placed_frame_buffer u ev) \/(exists z,paid_success a z ev rec /\u=set_locals(locals a)z) ->
qbb a ev rec u \/child_publication start a a u ev rec tail lower /\publication_kind a u(w2n op)).
{ intros [Ok|(z & (en & mid & Reach & ReturnG & Rows & Operand & Live & Fits & End) & Exit)].
- left;exact Ok.
- right.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Body ReturnG)as Time.
exact(generic_publication_kind (w2n op) input ctxt s0 k lower a en mid u ev rec tail root stack D U P Site Reach Nest
(proj1(proj1 Live))(proj2 Live) Fits
(proj2(proj1 Live))(or_intror Rows) ReturnG (N.le_trans _ _ _ Low Time)
ltac:(rewrite Exit;exact End) ltac:(cbn[List.In]in Two;intuition congruence) Ex ltac:(cbn[List.In]in Two;intuition congruence) (fun _=>Operand)). }
apply Use.
cbn[List.In]in Two;destruct Two as[E241|[E242|[]]].
- symmetry in E241.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 241)))by(rewrite Fetch,<-E241;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
(or_introl E241) ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ).
destruct(selected_warm_links a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex Links)as(W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch (or_introl E241))as Core.
pose proof(handles_from_core (dec_clock x) bs pl rows n bo arr tx log builder msg fence first
(runtime_msg_state_frame a (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Core)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(disp_room_241 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ _ _ Body).
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(warm_inv_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>paid_warm_seeds input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(readable_inv_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec (sender_site site) true with
|left Yes=>
let Facts:=paid_handler_pass input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
sender_readable_runtime 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))) R Yes Here En (proj1 Facts)
(ltac:(destruct(pass_trans x a z ev bs tx msg fence first (pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep & Reg);
exact(runtime_readable_sender 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe (runtime_msg_state_frame a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first x z addr Reg Key))))
|right No=>readable_rt_old _ (paid_nested_seed input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here (proj1(Bool.not_true_iff_false _)No) z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(paid_alive_writer input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(paid_handler_read input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:241=241 \/241=242)by auto.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(warm_room_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>paid_warm_seeds input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(readable_room_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec (sender_site site) true with
|left Yes=>
let Facts:=paid_handler_pass input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
sender_readable_runtime 241 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))) R Yes Here En (proj1 Facts)
(ltac:(destruct(pass_trans x a z ev bs tx msg fence first (pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep & Reg);
exact(runtime_readable_sender 241 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe (runtime_msg_state_frame a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first x z addr Reg Key))))
|right No=>readable_rt_old _ (paid_nested_seed input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here (proj1(Bool.not_true_iff_false _)No) z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Al].
2:{ apply bool_decide_spec in Al;subst f.
exact(paid_alive_room input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(paid_handler_room input ctxt s0 k lower a u e _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
rewrite E241 in Fund;intros h AtH _ En;exact(Fund h AtH En).
- symmetry in E242.
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 242)))by(rewrite Fetch,<-E242;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & Seed & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch
(or_intror E242) ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & RM & Links & Targ).
destruct(selected_warm_links a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex Links)as(W1 & W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch (or_intror(or_introl E242)))as Core.
pose proof(handles_from_core (dec_clock x) bs pl rows n bo arr tx log builder msg fence first
(runtime_msg_state_frame a (dec_clock x) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Core)as Ix.
pose proof(initialized_handler_layout input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(indexed_handles_frame (dec_clock x) a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(disp_room_242 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena _ _ _ Body).
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(warm_inv_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>paid_warm_seeds input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(readable_inv_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec (sender_site site) true with
|left Yes=>
let Facts:=paid_handler_pass input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
sender_readable_runtime 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))) R Yes Here En (proj1 Facts)
(ltac:(destruct(pass_trans x a z ev bs tx msg fence first (pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep & Reg);
exact(runtime_readable_sender 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe (runtime_msg_state_frame a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first x z addr Reg Key))))
|right No=>readable_rt_old _ (paid_nested_seed input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here (proj1(Bool.not_true_iff_false _)No) z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(paid_handler_read input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
{ intros e Rl Re Fe site f args Wm Ne Here.
pose proof(path_mapped _ _ _ _ M Re)as Me.
assert(Op:242=241 \/242=242)by auto.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(warm_room_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>paid_warm_seeds input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(readable_room_anch input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec (sender_site site) true with
|left Yes=>
let Facts:=paid_handler_pass input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
sender_readable_runtime 242 e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))) R Yes Here En (proj1 Facts)
(ltac:(destruct(pass_trans x a z ev bs tx msg fence first (pass_frame x a ev bs tx msg fence first eq_refl) (proj2 Facts))as(Keep & Reg);
exact(runtime_readable_sender 242 x e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe (runtime_msg_state_frame a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first x z addr Reg Key))))
|right No=>readable_rt_old _ (paid_nested_seed input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here (proj1(Bool.not_true_iff_false _)No) z p ls rt R En)
end)). }
apply orb_true_iff in Wm;destruct Wm as[Wm|Ga];[|apply bool_decide_spec in Ga;contradiction].
exact(paid_handler_room input ctxt s0 k lower a u e _ 242 ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here). }
rewrite E242 in Fund;intros h AtH _ En;exact(Fund h AtH En).
Qed.
End Qz2fb8.

Module Qz2fb9.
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz2ee6 Qz464 Qz3 Qz1 Qz2ee8 Qz2eed Qze7e Qz1bf Qze5 Qz1cb1 Qz248 Qz22 Qz1f29 Qz1f28 Qz1f2a Qz17 Qz946 Qz90 Qz2ff Qz2ee1 Qz60f Qz2ef0 Qz31f Qz7e Qz1233 Qz1a3 Qz1161 Qzd6c Qz5 Qz1d6a Qz100d Qz1d Qz1a2.
Import Qz2ef1.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Import alignment.
Theorem room_alive_readable saved input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
forall key,readable_phase true en tx key ->has_word en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
watched_bank saved o ev rec en ->watched_bank saved o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec((Bs & Ps) & Fits).
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz7e.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz7e.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached (function_body guestFn_is_account_alive) en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Whole B)as Tl.

pose proof(runtime_tables_data en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(get_account_optional_returns_scratch x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite (f_equal fst Data:memory last=memory u).
exact(readable_optional_high input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ At0 At) Rx Phase eq_refl Sp ltac:(lia) ltac:(lia) U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_introl eq_refl)).
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_intror(or_introl eq_refl))).
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_intror(or_intror(or_intror eq_refl)))).
+ rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
split;[|apply(watched_high saved en _ ev Fe Fits);intros addr Bnd;apply High;lia].
exact(qbb_data o last _ ev rec eq_refl (high_keys_banks o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma room_alive saved input ctxt s0 k lower (a u h o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "is_account_alive")args ->
direct_seed (before_mark mark body) h(strlit "is_account_alive") readable_rt ->
preserves_lexical_invocation(before_mark mark body)h(watched_bank saved o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
assert(Ien:watched_bank saved o ev rec(set_locals ls(dec_clock x)))by exact(watched_data saved o x _ ev rec eq_refl Ix).
destruct(executing_scratch_ptr _ ev rec(proj1(proj1(proj1 Ien))))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(room_alive_readable saved input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End Qz2fb9.

Module Qz2fba.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qz234c Qz2357 Qz2355 Qz235b Qz1aa3 Qz1aaf Qz3 Qz2a5 Qz1 Qz2eed Qz2ef8 Qze5 Qz1cb1 Qz22 Qz1f29 Qz17 Qz946 Qz2ff Qz60f Qz390 Qz2ef0 Qz7e Qzf17 Qz50 Qz51 Qz1a3 Qzd6c Qz5 Qz1d6a Qzf76 Qz1d Qz162 Qz4b.
Import Qz2ef1.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma qroom_frame saved (o x z:S) ev rec:
state_frame z=state_frame x ->watched_bank saved o ev rec x ->watched_bank saved o ev rec z.
Proof. intros E;exact(watched_data saved o x z ev rec(f_equal memory_globals E)). Qed.

Theorem deploy_storage_room saved input ctxt s0 k (s t o:S) ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start deploy_checks s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
frame_record ev ->w2n rec+104<=w2n ev ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
watched_bank saved o ev rec s ->watched_bank saved o ev rec t.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Ms) Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ exact(qroom_frame saved o s t ev rec Eq I). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(runtime_msg_state_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(block_read_mark_layout x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(qroom_frame saved o s x ev rec Ex I)as Ix.
destruct(executing_scratch_ptr x ev rec(proj1(proj1(proj1 Ix))))as(sp & Sp & Floor & Cap).
assert(Iy:watched_bank saved o ev rec y).
{ destruct Ix as(Ix & Fits).
split.
2:{ refine(watched_high saved x y ev Fr Fits _);intros addr Hi.
apply(block_read_mark_high x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n heap_limit)with scratchStart;lia. }
refine(high_keys_banks o x y ev rec Fr Gap _ _ (proj1 Ix)(proj2 Ix)).
- intros name In;apply G;unfold setter_layout_keys,frame_keys in *;cbn[List.map List.In]in In|-*;tauto.
- intros addr Hi;apply(block_read_mark_high x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n heap_limit)with scratchStart;lia. }
pose proof(qroom_frame saved o y a ev rec Ea Iy)as Ia.
apply(qroom_frame saved o b t ev rec Et).
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(create_root_nibble input ctxt s0 k a D Root)as(owner & nib & Bs & Nib & Nlo).
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name setter_layout_keys ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite (Ka _ (or_introl eq_refl)),BG in Bs;injection Bs as <-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold setter_layout_keys;cbn[List.map List.In];tauto]. }
assert(Ha:heap_ptr_at a hp)by(change(heap_ptr_at(state_frame a)hp);rewrite Ea;exact H).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct Ia as(Ia & Fits).
split.
2:{ refine(watched_high saved a b ev Fr Fits _);intros addr Hi.
refine(root_high_cell input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia) Ha Fit Spa ltac:(lia) U P ltac:(lia) Nib _ Read).
change(w2n heap_limit)with scratchStart in Lim;lia. }
refine(high_keys_banks o a b ev rec Fr Gap _ _ (proj1 Ia)(proj2 Ia)).
- intros name In;assert(Cases:List.In name root_keys \/name=strlit "scratch_ptr").
{ unfold frame_keys in In;unfold root_keys;cbn[List.map List.In]in In|-*;intuition congruence. }
destruct Cases as[InK| ->].
+ pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(full_globals_sound _ _ (@checked_keys_sound _ name) (function_body guestFn_ws_storage_root_of) (All name InK) a b _ (proj1 Ma) Read).
+ rewrite Spa;exact(sr_returns_scratch a b sp q Ma Spa Read).
- intros addr Hi;refine(root_high_cell input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia) Ha Fit Spa ltac:(lia) U P ltac:(lia) Nib _ Read).
change(w2n heap_limit)with scratchStart in Lim;lia.
Qed.
End Qz2fba.

Module Qz2fbb.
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz234c Qz3 Qz1 Qz2efb Qz2ee8 Qz2efa Qz2eed Qz2fba Qz1bf Qze5 Qz248 Qz1f28 Qz1f2a Qz17 Qz946 Qz944 Qz2ff Qz2ee1 Qz60f Qz2ef0 Qz19d Qz31f Qz7e Qzf17 Qz1233 Qz96b Qzc2c Qz2041 Qz1a3 Qz5 Qz1d6a Qz100d Qz1d Qz1a2.
Import Qz2ef1.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem deploy_room saved input ctxt s0 k (en z o:S) ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->deploy_seed en ->watched_bank saved o ev rec en ->watched_bank saved o ev rec z.
Proof.
intros D start Visit U P Run Low Fr Gap
(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & target & Sponge & RM & Tk & Bk & Addr) (I & Fits).
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(runtime_msg_state_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(table_resident_key_frame en e _ _ _ _ eq_refl Tk)as Te.
pose proof(resident_account_tables input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target
D Root U P ltac:(lia) Sponge Re Te (table_resident_key_frame en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 I)))as(sp & Sp & Floor & Cap).
pose proof(readable_account_light input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Fr Gap Re target (or_intror Te)eq_refl Sp Floor Cap(qbb_frame o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:has_word x(strlit "addr")target)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
assert(Fit:parent_watch saved mid ev).
{ refine(watched_high saved en mid ev Fr Fits _);intros addr H.
exact(readable_account_high input ctxt s0 k e mid value addr sp lower bs pl rows n bo arr tx log builder msg fence first
D Root Re target (or_intror Te) eq_refl Sp ltac:(lia) ltac:(lia) U P Get ltac:(lia)). }
apply(qroom_frame saved o last z ev rec Frame).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(deploy_storage_room saved input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Post) U P Tail ltac:(lia) Fr Gap Key
(runtime_msg_state_frame mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(qroom_frame saved o mid x ev rec eq_refl (conj Im Fit))).
Qed.

Lemma room_account_deployable saved input ctxt s0 k lower (a u h o:S) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "account_deployable")args ->
direct_seed (before_mark mark body) h(strlit "account_deployable") deploy_seed ->
preserves_lexical_invocation(before_mark mark body)h(watched_bank saved o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(deploy_room saved input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(watched_data saved o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl).
Qed.
End Qz2fbb.

Module Qz2fbc.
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import Qz464 Qz1bbd Qzdff Qz1cad Qz2e57 Qz2eed Qz1f27 Qz2eee Qze5 Qz2bf Qz248 Qz1ca5 Qz45f Qz195d Qz1c15 Qz17 Qz2ff Qz31f Qz51 Qz1233 Qz5 Qz100d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition room_direct (writers:funname->bool) f:=bool_decide(f=strlit "u256_lt") ||
bool_decide(f=strlit "charge_state_gas") ||writers f.
Definition room_special (p:prog 64):=retclear_site p ||match p with panLang.Store a e=>slot_write[64;72;184]a e |_=>false end.
Definition room_checked writers:=checked_extra_effects room_special(room_direct writers).
Example room_segments:
room_checked create_get(before_mark gc_m1 gc_body)=true /\
room_checked create_reads(before_mark gc_m2 gc_rest1)=true /\
room_checked tail_effect(before_mark sc_mark gc_rest2)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition room_gc {F}(o:state 64 F) ev rec(q:panLang.prog 64)(s:state 64 F)(writers:funname->bool):=
forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation q s(qroom o ev rec)site f args.

Lemma room_direct_keep {F}(s t o:state 64 F) ev rec stmt r writers:
room_checked writers stmt=true ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->
room_gc o ev rec stmt s writers ->qroom o ev rec s ->evaluate(stmt,s)=(r,t) ->launch_flow r ->qroom o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qroom o ev rec).
assert(Transfer:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(qroom_data o x y ev rec E)).

assert(Calls:forall site f args,writes_or_reads(room_direct writers)f=true ->calls_here site f args ->preserves_lexical_invocation stmt s Q site f args).
{ intros site f args B Here.
apply orb_true_iff in B as[Ar|B].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q f Ar Transfer M site args Here). }
unfold room_direct in B;rewrite !Bool.orb_true_iff in B;destruct B as[[Lt|Cg]|Wg].
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;apply lexical_invocation_from_reached;exact(charge_inv_room stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }

refine(lexical_phrase_check stmt s Q (fun x y=>qroom_data o x y ev rec) (fun p=>room_special p || arithmetic_read_only(arithmetic_reader 5)p) _ _ Calls stmt Check s r t(lr0 _ _)Qs Run Flow).
intros q Kind x r0 z Route Ix Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(qroom_data o x z ev rec(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1 Mx)Body)Ix). }
unfold room_special in Sp;apply orb_true_iff in Sp as[Rc|Sp].
- apply retclear_shape in Rc;subst q.
exact(retclear_room x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
exact(store_room x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.
End Qz2fbc.

Module Qz2fbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz232c Qz232b Qz232a Qz23b5 Qz2c8 Qz1c2a Qz1cad Qz2f44 Qz18c1 Qz248 Qz191 Qz17 Qz90 Qz7e Qz51 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.

Import ListNotations.
Lemma path_room_bind (s w:S) k sh f args b:
caller_path warming_head gc_rest1 w(DecCall k sh f args b)s ->
exists pc ls rt v mid,Qz7e.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\shape_of v=sh /\shape_of v=rt /\
caller_path warming_head gc_rest1 w b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path;inversion Path;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|split;[reflexivity|eassumption]]]]. Qed.

Lemma creation_first_prefix (en w:S):
mapped en ->reached gc_body en gc_rest1 w ->
exists pre,evaluate(before_mark gc_m1 gc_body,en)=(None,pre) /\memory_globals pre=memory_globals w.
Proof.
intros M At.
pose proof(sequence_spine_path warming_head warming_clear warming_closed gc_body warming_spine en w gc_rest1 (proj1 M) At eq_refl)as Path.
rewrite sender_shape in Path.
destruct(Qz18c1.path_seq _ _ _ _ _ _ Path eq_refl)as(u & Guard & Rest).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ Rest eq_refl)as(cd & E1 & S1 & P1).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ P1 eq_refl)as(empty & E2 & S2 & P2).
destruct(Qz18c1.path_seq _ _ _ _ _ _ P2 eq_refl)as(y & Clear & P3).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ P3 eq_refl)as(m & E3 & S3 & P4).
destruct(caller_path_dec_shape _ _ _ _ _ _ _ _ P4 eq_refl)as(v & E4 & S4 & Last).

set(x:=set_var(strlit "sender_address")v(set_var(strlit "msg")m y))in *.
rewrite sender_binding in Last.
destruct(path_room_bind _ _ _ _ _ _ _ Last)as(p & ls & rt & rv & z & Enter & Run & Sh & Ty & Next).
rewrite compare_shape in Next.
destruct(path_room_bind _ _ _ _ _ _ _ Next)as(b & l & ty & val & t & E & Call & Sh2 & Ty2 & Tail).
set(post:=set_var(strlit "sender")rv(set_locals(locals x)z))in *.
rewrite(proj2 gc_cut1)in Tail.
destruct(Qz18c1.path_seq _ _ _ _ _ _ Tail eq_refl)as(q & Branch & End).
pose proof(Qz18c1.path_at _ _ _ _ End eq_refl)as ->.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch.
destruct(eval _ gc_c1)as[[[word0]| |]|]in Branch;try discriminate Branch.
destruct(negb _)in Branch;[exact(False_rect _(rejected_creation_stops _ _ Branch))|].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;injection Branch as <-.
refine(before_mark_state gc_m1 gc_t1 (set_var(strlit "insufficient")val(set_locals(locals post)t)) _ _ _).
rewrite sender_shape;unfold post,x.
eapply after_seq;[reflexivity|exact Guard|].
eapply after_dec;[reflexivity|exact E1|exact S1|].
eapply after_dec;[reflexivity|exact E2|exact S2|].
eapply after_seq;[reflexivity|exact Clear|].
unfold sender_read.
eapply after_dec;[reflexivity|exact E3|exact S3|].
eapply after_dec;[reflexivity|exact E4|exact S4|].
rewrite sender_binding.
eapply after_bind;[reflexivity|exact Enter|exact Run|exact Sh|exact Ty|].
rewrite compare_shape.
eapply after_bind;[reflexivity|exact E|exact Call|exact Sh2|exact Ty2|].
apply at_mark;reflexivity.
Qed.
End Qz2fbd.

Module Qz2fbe.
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import HostMemory.
Import Qz2c8 Qz1cad Qz2e57 Qz2f49 Qz2eed Qz2fbc Qz2f62 Qz1f27 Qz2eee Qz2fbd Qze5 Qz248 Qz17 Qz2ff Qz7e Qz5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma creation_room_path (en h w o:S) ev rec:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->qroom o ev rec en ->
reached gc_body en gc_rest2 h ->reached gc_rest2 h sc_call w ->
room_gc o ev rec (before_mark gc_m1 gc_body) en create_get ->
(forall x,reached gc_body en gc_rest1 x ->room_gc o ev rec (before_mark gc_m2 gc_rest1) x create_reads) ->
room_gc o ev rec (before_mark sc_mark gc_rest2) h tail_effect ->
qroom o ev rec w.
Proof.
intros M Fe Gap I Reach Site First Middle Last.
destruct room_segments as(K1 & K2 & K3).
destruct(nonce_branch_path en h gc_rest2 (proj1 M) Reach (or_intror eq_refl))as(x & Enter & Path).
destruct(creation_first_prefix en x M Enter)as(pre & Run & Data).
pose proof(qroom_data o pre x ev rec (eq_sym Data)
(room_direct_keep en pre o ev rec _ None create_get K1 M Fe Gap First I Run Logic.I))as Ix.
destruct(before_mark_state _ _ _ _ _ Path)as(mid & Run2 & Data2).
pose proof(qroom_data o mid h ev rec (eq_sym Data2)
(room_direct_keep x mid o ev rec _ None create_reads K2 (path_mapped _ _ _ _ M Enter)
Fe Gap (Middle x Enter) Ix Run2 Logic.I))as Ih.
pose proof(path_mapped _ _ _ _ M Reach)as Mh.
destruct(before_mark_state _ _ _ _ _ (start_caller_path _ _ _ start_spine_checked (proj1 Mh) Site))as(stop & Run3 & Data3).
exact(qroom_data o stop w ev rec (eq_sym Data3)
(room_direct_keep h stop o ev rec _ None tail_effect K3 Mh Fe Gap Last Ih Run3 Logic.I)).
Qed.
End Qz2fbe.

Module Qz2fbf.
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz3 Qz2ee8 Qz2eed Qze7e Qz1bf Qze5 Qz248 Qz1f25 Qz1f28 Qz1f2a Qz17 Qz2ff Qz2ee1 Qz60f Qz2ef0 Qz31f Qz7e Qz1233 Qz1a3 Qz5 Qz1d6a Qz100d Qz1d Qz1a2 Qz2fb0.
Import Qz2ef1.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma room_get_account saved input ctxt s0 k lower (a u h o:S) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
direct_seed (before_mark mark body) h(strlit "get_account") readable_rt ->
preserves_lexical_invocation(before_mark mark body)h(watched_bank saved o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route (Ix & Fits) Enter Body Fl.
split;[exact(direct_get_account input ctxt s0 k lower a u h o ev rec mark body site args
D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(qbb_data o x _ ev rec eq_refl Ix).
destruct(executing_scratch_ptr _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- apply(watched_high saved x z ev Fe Fits);intros addr A.
exact(readable_account_high input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first
D Re RM key Kp Ka Spen ltac:(lia) ltac:(lia) U P Body Low).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End Qz2fbf.

Module Qz2fc0.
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz1e5b Qz2f9 Qz2a0 Qzdb Qz3 Qz1 Qz1cad Qz2eed Qz2eff Qzd91 Qze5 Qz248 Qz1f29 Qz1f25 Qz1f28 Qz1f2a Qz17 Qz2e4 Qz1686 Qz2ef0 Qz31f Qz50 Qz843 Qz1233 Qz96b Qz684 Qze51 Qz1684 Qzd6c Qz5 Qz1d6a Qz9fd Qz100d Qz152 Qzda Qz162 Qze84 Qz4b.
Import Qz2ef1.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

(* The CREATE prefix never truncates the warm table. Its setter can
   protect the stack using just the ordinary reusable row invariant. *)
Theorem warm_reusable_room {F} saved(s t o:state 64 F) ev rec r hp addr ret:
frame_record ev ->w2n rec+104<=w2n ev ->w2n heap_limit<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->gas_cell s ev 168=Word(table_address r) ->
reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->parent_watch saved s ev ->parent_watch saved t ev.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs & Ps) Run.
set(tab:=table_address r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:gas_cell s ev 168=Word(load_table(memory s)ev 168))by apply load_cell_word.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s ev 168(load_table(memory s)ev 168)Ev D(load_cell_word s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
pose proof(reusable_set_high en fin hp r addr(n2w 1)rv(reusable_ready_frame s en hp r eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(htab_set_frame_keys en fin _(proj1 Men)SetCall)as G.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
destruct(high_keys_banks o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf & Pf).
intros Fit;apply(watched_high saved s t ev Fr Fit).
intros a A;rewrite(f_equal memory FrT:memory t=memory fin);apply High;lia.
Qed.

Lemma creation_warm_room saved (s o:S) ev rec site args:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->creation_warm_row s ev ->
calls_here site(strlit "warm_address")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s(watched_bank saved o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap (hp & row & Cell & Ready & Hp & Lim) Here x p ls rt r z Route (Ix & Fits) Enter Body Fl.
split;[exact(creation_warm_invocation s o ev rec site args M Fe Gap
(ex_intro _ hp(ex_intro _ row(conj Cell(conj Ready(conj Hp Lim)))))Here x p ls rt r z Route Ix Enter Body Fl)|].
change(lreach (Seq(panLang.Call(Some(None,None))(strlit "warm_address")
[Var Local(strlit "contract_address")])after_create_warm)s site x)in Route.
assert(E:x=s).
{ destruct(lreach_seq_inv _ _ _ _ _ Route)as[[_ E]|[L|(u & _ & L)]];[exact E| |].
- destruct(lreach_call_inv _ _ _ _ _ _ L)as[[_ E]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[exact E|discriminate Eq].
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs & _ & Look & _).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
set(en:=set_locals ls(dec_clock s))in *.
pose proof(proj1(proj1 Ix))as Ex.
destruct(executing_scratch_ptr s ev rec Ex)as(sp & _ & Low & High).
assert(HL:w2n heap_limit<=w2n rec)by(change(w2n heap_limit)with scratchStart;lia).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(warm_reusable_room saved en z o ev rec row hp addr rv Fe Gap HL M (proj1(proj1 Ex)) Cell
(reusable_ready_frame s en hp row eq_refl Ready) Hp Lim Addr (qbb_data o s en ev rec eq_refl Ix) Body Fits).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm en z ex(proj1 M)Body).
Qed.
End Qz2fc0.

Module Qz2fc1.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz1cad Qz2e57 Qz2f4a Qz2eed Qz1f27 Qz2eee Qz2fb9 Qz2fbb Qz2ef2 Qz2fbe Qz2fbf Qz2fc0 Qz1bf Qze5 Qz22 Qz17 Qz2ff Qz60f Qz7e Qz1a3 Qz5 Qz1d Qz2f3f Qz2f5c.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Lemma creation_room_of_inputs input ctxt s0 k lower (a u e:RunState) ev rec d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->reached frame_dispatch_call a(creation_handler d)e ->
inputs92 d e ev rec ->
(forall en,reached(creation_handler d)e gc_body en ->qroom e ev rec en) ->
forall h w,reached(creation_handler d)e gc_rest2 h ->reached gc_rest2 h sc_call w ->qroom e ev rec w.
Proof.
intros D start U P Site Body Low Fr Gap Rd (G & T).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qz22.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
intros Seed h w Rh Rw.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rd))as Map.
destruct(handler_nonce_origin d e h (proj1 Map)Rh)as(en & At & Path).
destruct(G en At)as(Get & Inc & Others).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as R.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site R))as Me.
refine(creation_room_path en h w e ev rec Me Fr Gap (Seed en At) Path Rw _ _ _).
- intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
exact(room_get_account None input ctxt s0 k lower a u en e ev rec gc_m1 gc_body site args
D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm & Alive & Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+ apply bool_decide_spec in W;subst f.
exact(creation_warm_room None s e ev rec site args Ms Fr Gap Warm Here).
+ apply bool_decide_spec in A;subst f.
exact(room_alive None input ctxt s0 k lower a u s e ev rec gc_m2 gc_rest1 site args
D U P Site (reached_trans _ _ _ _ _ _ R Rs) Body Low Ms Fr Gap Here Alive).
+ apply bool_decide_spec in B;subst f.
exact(room_account_deployable None input ctxt s0 k lower a u s e ev rec gc_m2 gc_rest1 site args
D U P Site (reached_trans _ _ _ _ _ _ R Rs) Body Low Ms Fr Gap Here Deploy).
- intros site f args Name Here;unfold tail_effect,create_inc in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
+ exact(tail_nonce_room None input ctxt s0 k lower a u h e ev rec site args D U P Site
(reached_trans _ _ _ _ _ _ Rd Rh) Body Low (path_mapped _ _ _ _ Map Rh) Fr Gap Here (proj1(T h Rh))).
+ exact(room_child_message None input ctxt s0 k lower a u h e ev rec sc_mark gc_rest2 site args D U P Site
(reached_trans _ _ _ _ _ _ Rd Rh) Body Low Fr Gap Here).
Qed.
End Qz2fc1.

Module Qz2fc2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import alist.
Import extra.
Import Qz2378 Qz2324 Qz25b2 Qz2345 Qz2364 Qz2363 Qz235f Qz2f18 Qz436 Qz46 Qze5 Qz400 Qz1f24 Qz17 Qz2ff Qz96b Qz5 Qz162 Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).

Lemma fresh_output_room (x y o:S) ev rec hp stop:
frame_record ev ->w2n rec+104<=w2n ev ->fresh_output x y hp stop ->
rjbL o ev rec x /\parent_push_fits x ev ->rjbL o ev rec y /\parent_push_fits y ev.
Proof.
intros Fe Gap H (I & Fits).
split;[exact(fresh_output_light x y o ev rec hp stop Fe Gap H I)|].
refine(fits_fields x y ev Fits _).
intros i [-> | ->];apply(fresh_high _ _ _ _ H);
destruct Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma creation_pair_room (h:S) ev rec second:
mapped h ->Scratch h ->frame_record ev ->w2n rec+104<=w2n ev ->
pair_rule(creation_prefix second)h(fun x=>rjbL h ev rec x /\parent_push_fits x ev).
Proof.
intros M Layout Fe Gap.
apply pair_from_output;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(heap_next hp size)).
{ destruct I as((_ & _ & h0 & fp & sp & (Hp & _) & _ & Top & _) & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
refine(fresh_output_room x z h ev rec hp(heap_next hp size)Fe Gap _ I).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(creation_scratch h en second _ M Layout Visit)as ScratchE.
destruct(writer_destination en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(e:=set_locals ls(dec_clock en))in *.
refine(writer_fresh x e z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:heap_ptr_at e(heap_next hp size)).
{ change(heap_ptr_at en(heap_next hp size));unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(salt_cells e z hp val (proj1 Me) Dest _ Run).
change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
change(w2n heap_limit)with scratchStart in Cap;lia.
- exact(create_output_frame e z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
- exact(create2_output_frame e z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
Qed.
End Qz2fc2.

Module Qz2fc3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz464 Qz235e Qz2873 Qz25b2 Qz235f Qz1be5 Qz1bbd Qz1cac Qze5 Qz1f24 Qz2fac Qz1c15 Qz17 Qzed6 Qz2ff Qz31f Qz7e Qz461 Qz96b Qz1a3 Qz5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Prefix.
Context {F:Type}(o:state 64 F)(ev rec:word 64).
Hypotheses (Fr:frame_record ev)(Gap:w2n rec+104<=w2n ev).
Local Abbreviation Entry:=(rjbL o ev rec).
Local Abbreviation Inv:=(fun x=>Entry x /\parent_push_fits x ev).

Lemma creation_light_room (h y:state 64 F) early second:
mapped h ->
(forall site f args,(f=strlit "extend_memory" \/second=false /\f=strlit "get_account") ->calls_here site f args ->
preserves_invocation(creation_cut early second)h Inv site f args) ->
pair_rule(creation_cut early second)h Inv ->
Entry h ->evaluate(creation_cut early second,h)=(None,y) ->Inv y.
Proof.
intros M Writers Pair Seed Run.
assert(Scan:forall n q,checked_extra_effects(pair_store second n)(effect_function(pair_boundary second)5)q=true ->
preserves_phrase(creation_cut early second)h Inv q).
{ intros n;induction n as[|n IH].
all:intros q Check.
all:refine(light_room_suffix o ev rec Fr Gap h (creation_cut early second) (pair_boundary second)
(fun f=>negb second &&bool_decide(f=strlit "get_account")) _ _ Check _ M _ _).
all:try solve[
intros f B;unfold pair_boundary in B;rewrite !orb_true_iff in B;
destruct B as[[Core|Rd]|[Ex|Wr]];
[left;apply andb_true_iff in Core;exact(proj1 Core)
|right;left;unfold create_rd in Rd;rewrite !orb_true_iff in Rd;
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity
|apply bool_decide_spec in Ex;subst f;left;reflexivity
|now right;right]].
all:try solve[
intros site f args B W Here x p ls rt v z Visit;
refine(Writers site f args _ Here x p ls rt v z Visit);
unfold pair_boundary in B;destruct W as[W|Extra];
[rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B;
apply orb_true_iff in B as[R|R];
[unfold create_rd in R;rewrite !orb_true_iff in R;
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W
|apply orb_true_iff in R as[Ex|Extra];[left;now apply bool_decide_spec in Ex|]]
|];right;apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;auto].
- intros p Sp Off;destruct(pair_store_inv _ _ _ Sp Off)as(fuel & k & size & f & args & tail & Bad & _);discriminate Bad.
- intros p Sp Off Same x v z Visit.
destruct(pair_store_inv _ _ _ Sp Off)as(fuel & k & size & f & args & tail & E & -> & Fill & Next).
injection E as <-.
exact(Pair k size f args tail Fill Same(IH tail Next)x v z Visit). }
destruct(creation_pop_shape early second)as(key & sh & es & tail & Shape & Check).
rewrite Shape in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(static_guard,h))as[[err|]e]eqn:Guard in Run;[discriminate Run|].
set(stmt:=DecCall key sh(strlit "stack_pop")es tail)in *.
assert(Visit:reached(creation_cut early second)h stmt e).
{ rewrite Shape;eapply reached_child;[exact(reached_root _ _)|exact(seq_right_run _ _ _ _ Guard)]. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) static_guard ltac:(vm_compute;reflexivity) h e _ (proj1 M) Guard)as G.
destruct(evaluate_invariants _ _ _ _ Guard)as(D & _ & Bt & _).
pose proof(Qz2fac.entry_transfer o ev rec)as Tr.
pose proof(Tr h e G D Bt Seed)as Ie.
pose proof(proj1(proj1 Ie))as St.
refine(start_with_pop e y key sh es tail ev rec Entry Me Fr St Tr _ _ Ie Run).
2:{ intros u r z At;exact(Scan 2%nat tail Check u r z (reached_trans _ _ _ _ _ _ Visit At)). }
assert(Here:calls_here stmt(strlit "stack_pop")es)by(split;reflexivity).
intros x p ls rt r z At Ix Enter Body Fl.
pose proof Ix as((Sx & Ox) & Bf & Ga).
split.
- exact(banked_stack_invocation _ e o ev rec stmt(strlit "stack_pop")es Me Fr Gap eq_refl Here x p ls rt r z At(proj1 Ix)Enter Body Fl).
- exact(proj2(buffer_arenas_stack_invocation _ e ev rec Me Fr stmt _ es (or_introl eq_refl) Here x p ls rt r z At
(conj Sx(conj Bf Ga))Enter Body Fl)).
Qed.

End Prefix.
End Qz2fc3.

Module Qz2fc4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz285d Qz3 Qz2f12 Qz1cad Qz2f40 Qz2f1b Qz2fc2 Qz1569 Qz436 Qz1bf Qze5 Qz400 Qz1cab Qz2fc3 Qz1f24 Qz17 Qzdfe Qz2ff Qz2fb4 Qz60f Qz7e Qz50 Qz96b Qz1a3 Qz5 Qz1d Qz2f3f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma handler_room_creation input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall en,reached(creation_handler d)e gc_body en ->parent_push_fits en ev.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed en At.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
destruct(generic_entry_prefix d e en (proj1 M) At)as(pre & Run & Frame).
assert(Full:rjbL e ev rec pre /\parent_push_fits pre ev).
{ refine(creation_light_room e ev rec Fr Gap e pre false d M _ (creation_pair_room e ev rec d M Scratch Fr Gap) (proj1 Seed) Run).
intros site f args [-> | (-> & ->)] Here.
- intros x p ls rt r z At0 (Ix & Fits) Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At0)as Mx.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Root At0 Here)as(site' & Root' & Here').
split;[exact(light_extend start x z e site' ev rec args p ls rt r C Root' Here' Mx Fr Gap Ix Enter Body Fl)|].
exact(fits_extend start x z site' ev rec args p ls rt r C Root' Here' Mx Fr Gap
(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix)) Enter Body Fl Fits).
- refine(readable_room_anch input ctxt s0 k lower a u e e ev rec create_mark (function_body guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt Hit Enter.
destruct Seed as(I & (Idx & Target) & _).
exact(creation_runtime start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target Hit Here Enter). }
change(parent_push_fits(state_frame en)ev);rewrite Frame;exact(proj2 Full).
Qed.
End Qz2fc4.

Module Qz2fc5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz464 Qz1be Qz25b2 Qz285c Qz1be5 Qz1bbd Qzdb Qz3 Qzfc9 Qzd91 Qz46 Qze5 Qz2bf Qz1c9a Qz1f24 Qz1c15 Qz17 Qz971 Qz944 Qzed6 Qz2ff Qz16b7 Qz31f Qz461 Qz51 Qz843 Qz484 Qz255 Qz96b Qz5 Qz1a2 Qz64.
Import Qz1569 Qz2ed6 Qz1f28 Qz45f Qz1bb9 Qz1c0b Qzf95 Qz1918 Qz4c Qz7e Qz1 Qz1b14 Qz2e58 Qz1d Qz50 Qz13d6 Qz45b.
Import Qz248 Qz2e67 Qz2da Qz13ce Qz1bed.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

(* Protect either the parent frame pointer or a word below the scratch arena. *)
Definition launch_cell {F}(o:state 64 F) ev rec base off (x:state 64 F):=
rjbL o ev rec x /\gas_cell x base off=gas_cell o base off.
Definition launch_location (ev base:word 64) off :=
(base=ev /\off=112) \/w2n(base+n2w off)%w+8<=scratchStart.

Lemma launch_cell_slot {F}(x:state 64 F) ev rec base off:
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state x ev rec ->
launch_location ev base off ->
let a:=(base+n2w off)%w in
kept_class ev rec a /\handler_outside ev rec a /\cellP x ev rec a(memory x a).
Proof.
intros Fe Gap Live [(-> & ->)|Low].
- exact(target_slot x ev rec Fe Gap Live).
- exact(below_slot x ev rec _ Fe Gap Live Low).
Qed.

Lemma expand_target_slot_at {F} base off(start x z o:state 64 F) site ev rec args p ls rt r:
panSem.code start=guest_table ->reached Qz1d.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->rjbL o ev rec x ->
Qz7e.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
gas_cell z base off=gas_cell x base off.
Proof.
intros Cs Root Here Mx Fe Gap Loc((Sx & Ox) & Bf & Ba) Enter Body Fl.
assert(Fn:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached Qz1d.entry_call start expand_body u).
{ eapply reached_child;[exact Root|];destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(initialized_expansion_request start u Cs Hit)as(amount & Arg & Small).
destruct(expand_facts u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & Heap).
destruct Loc as[(-> & ->)|Low];[|exact(Heap _ Low)].
unfold gas_cell;apply Hz;
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;
change(scratchStart<=w2n ev)in Pf;try(intro Eq;apply(f_equal(@w2n 64))in Eq);
rewrite !frame_slot_offset in * by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma launch_store_slot_at {F} base off(x z o:state 64 F) ev rec a e r:
slot_write[72;184]a e=true ->frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->
rjbL o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->launch_flow r ->gas_cell z base off=gas_cell x base off.
Proof.
intros Sq Fe Gap Loc Ix Run Flow.
pose proof Ix as((Sx & _) & _);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
unfold gas_cell;apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
change(scratchStart<=w2n ev)in Pf.
intro Same;apply(f_equal(@w2n 64))in Same.
destruct Loc as[(-> & ->)|Low];rewrite !Off in Same by(cbn in In;intuition lia);cbn in In;intuition lia.
Qed.

Theorem marked_target_phrase_at base off (start e o:state 64 HostMemory.HostMemory) f0 ev rec mark bound special q:
checked_extra_effects special(effect_function bound 5)q=true ->
panSem.code start=guest_table ->reached Qz1d.entry_call start(function_body f0)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->
(forall site f args,bound f=true ->member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark mark(function_body f0))e(launch_cell o ev rec base off)site f args) ->
(forall site f args,bound f=true ->launch_bnd f=false ->calls_here site f args ->
preserves_invocation(before_mark mark(function_body f0))e(launch_cell o ev rec base off)site f args) ->
(forall p,special p=true ->launch_store p=false ->
(forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->launch_cell o ev rec base off x ->launch_cell o ev rec base off z) ->
preserves_phrase(before_mark mark(function_body f0))e(launch_cell o ev rec base off)p) ->
preserves_phrase(before_mark mark(function_body f0))e(launch_cell o ev rec base off)q.
Proof.
intros Check Cs Root M Fe Gap Loc Writers Other Extra.
set(Q:=launch_cell o ev rec base off).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _ (H & Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
refine(checked_extra_effects_sound _ e Q T _(checked_function_invocation _ _ Q T bound _ M 5)M special _ _ Check).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
destruct(launch_bnd f)eqn:BaseCase.
2:{ exact(Other site f args B BaseCase Here x p ls rt r0 z At Full Enter Body Fl). }
rename B into Registered;rename BaseCase into B.
pose proof Full as(Ix & Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold launch_bnd in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold setup_reader in Rd;apply member_name_in in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Full Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
destruct(launch_cell_slot x ev rec base off Fe Gap Sx Loc)as(Clear & _ & S).
exact(eq_trans(proj2(proj2(packet_stack_writer _ e ev rec _ _ M Fe Gap Clear site (strlit "charge_gas") args eq_refl Here x p ls rt r0 z At S Enter Body Fl)))Slot).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP guest_table(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(function_body guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(cost2_keep(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(load_cell_word _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold memory_globals;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(p,set_locals ls(dec_clock x))(proj1 Mx)(quiet_callee x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(banked_stack_invocation _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(buffer_arenas_stack_invocation _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
split;[exact(conj Bz0(conj Bz Az))|].
destruct(launch_cell_slot x ev rec base off Fe Gap Sx Loc)as(Clear & _ & S).
exact(eq_trans(proj2(proj2(packet_stack_writer _ e ev rec _ _ M Fe Gap Clear site (strlit "stack_pop") args eq_refl Here x p ls rt r0 z At S Enter Body Fl)))Slot).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(evm_safe_callee_sound 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP guest_table(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(function_body guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(to_address_masked_writes(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
split.
2:{ rewrite <-Slot;unfold gas_cell;apply Mem;left;change(scratchStart<=w2n ev)in Pf.
destruct Loc as[(-> & ->)|Low];[rewrite frame_slot_offset by lia;lia|lia]. }
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Registered Wr Ne Here x p ls rt r0 z At Full Enter Body Fl)].
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
split.
2:{ exact(eq_trans(expand_target_slot_at base off start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Loc Ix Enter Body Fl)Slot). }
exact(light_extend start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
- intros part CheckPart;destruct(launch_store part)eqn:Sp;[|exact(Extra part CheckPart Sp T)].
intros x r0 z At (Ix & Slot) Body Fl;destruct part;try discriminate Sp.
split;[|exact(eq_trans(launch_store_slot_at base off x z o ev rec _ _ r0 Sp Fe Gap Loc Ix Body Fl)Slot)].
exact(light_launch_store_keep x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.

Theorem marked_prefix_target_at base off (start e y o:state 64 HostMemory.HostMemory) f0 ev rec r mark bound:
checked_extra_effects launch_store(effect_function bound 5)(before_mark mark(function_body f0))=true ->
panSem.code start=guest_table ->reached Qz1d.entry_call start(function_body f0)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->
(forall site f args,bound f=true ->member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(before_mark mark(function_body f0))e(launch_cell o ev rec base off)site f args) ->
(forall site f args,bound f=true ->launch_bnd f=false ->calls_here site f args ->
preserves_invocation(before_mark mark(function_body f0))e(launch_cell o ev rec base off)site f args) ->
launch_cell o ev rec base off e ->evaluate(before_mark mark(function_body f0),e)=(r,y) ->launch_flow r ->
launch_cell o ev rec base off y.
Proof.
intros Check Cs Root M Fe Gap Loc Writers Other Ie Run Flow.
refine(marked_target_phrase_at base off start e o f0 ev rec mark bound launch_store _ Check Cs Root M Fe Gap Loc Writers Other _
e r y(reached_root _ _)Ie Run Flow).
intros part On Off;congruence.
Qed.

Theorem quiet_prefix_target_at base off (start e y o:state 64 HostMemory.HostMemory) f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=guest_table ->reached Qz1d.entry_call start(function_body f0)e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->
(forall site f args,member_name setup_writers f=true ->f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(started_prefix(function_body f0))e(launch_cell o ev rec base off)site f args) ->
launch_cell o ev rec base off e ->evaluate(started_prefix(function_body f0),e)=(r,y) ->launch_flow r ->
launch_cell o ev rec base off y.
Proof.
intros Kind Cs Root M Fe Gap Loc Writers Ie Run Flow.
assert(Check:checked_extra_effects launch_store(effect_function launch_bnd 5)(started_prefix(function_body f0))=true)
by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(marked_prefix_target_at base off start e y o f0 ev rec r started_mark launch_bnd Check Cs Root M Fe Gap Loc (fun site f args _=>Writers site f args) _ Ie Run Flow).
intros site f args Yes No;rewrite Yes in No;discriminate No.
Qed.
End Qz2fc5.

Module Qz2fc6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import alist.
Import extra.
Import HostMemory.
Import Arith.Wf_nat.
Import Qz464 Qz2378 Qz235e Qz2324 Qz2345 Qz2364 Qz2363 Qz235f Qz1bbd Qzdb Qz3 Qz2f18 Qz1cac Qz436 Qz46 Qze5 Qz400 Qz1cab Qz45f Qz2ed6 Qz1f24 Qz1c15 Qz17 Qzed6 Qz2ff Qz31f Qz7e Qz461 Qz2fc5 Qz5 Qz1d Qz162 Qz4b Qz2e67 Qzd6c Qz2f4 Qz5da Qz5db Qz5d9 Qz634 Qz5f9.
Open Scope N_scope.

Definition creation_destination (p:prog 64):bool:=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "compute_contract_address") ||bool_decide(f=strlit "compute_create2_contract_address")
|_=>false end.
Lemma creation_destination_checked:
forallb(excluded_entry creation_destination Qz5da.writer_family)(functions guestAst)=true /\
forall second,output_tail_floor_check(creation_prefix second)=true.
Proof. split;[vm_compute;reflexivity|intros [];vm_compute;reflexivity]. Qed.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).


Lemma creation_output_room (h en:S) second msg f args size b (hp:word 64):
mapped h ->receipt_root h msg ->output_callee f size b ->
reached (creation_prefix second) h(panLang.Call(Some(None,None))f args)en ->
heap_ptr_at en(heap_next hp size) ->w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n(msg+n2w 32)%w /\w2n(msg+n2w 32)%w+8<=w2n hp.
Proof.
intros M (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & R & Low) Kind Visit Ptr Top.
destruct R as(q & old & fresh & warm & P & _ & Cap & A & B & C & D & E & _).
assert(Init:pointer_property(above_floor(w2n msg+176))h)by(exists q;split;[exact P|lia]).
assert(Obs:creation_destination(panLang.Call(Some(None,None))f args)=true).
{ destruct Kind as[(_ & -> & _)|(_ & [(-> & _)|(-> & _)])];vm_compute;reflexivity. }
destruct(observed_output_floor creation_destination _ h en _ _ (proj1 creation_destination_checked)
(proj1 M)(proj2 creation_destination_checked second)Init Visit Obs)as(stop & Hp & Floor & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in Hp;injection Hp as <-.
assert(Sz:w2n size<=32)by(destruct Kind as[(-> & _)|(-> & _)];vm_compute;discriminate).
change(w2n heap_limit)with 2952790016 in *.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
unfold heap_next in Floor;rewrite w2n_align in Floor.
unfold word_add in Floor;rewrite !w2n_n2w in Floor;change(w2n(n2w 7:word 64))with 7 in Floor;
change(dimword 64)with 18446744073709551616 in Floor.
rewrite !N.mod_small in Floor by lia;change (2^3) with 8 in Floor.
pose proof(N.div_mod (w2n hp+(w2n size+7))8 ltac:(discriminate));lia.
Qed.
End Qz2fc6.

Module Qz2fc7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import alignment.
Import SourceSemantics Parameters.
Import asm.
Import alist.
Import extra.
Import HostMemory.
Import Arith.Wf_nat.
Import Qz464 Qz2378 Qz235e Qz2324 Qz2345 Qz2364 Qz2363 Qz235f Qz1bbd Qzdb Qz3 Qz2f18 Qz1cac Qz436 Qz46 Qze5 Qz400 Qz1cab Qz45f Qz2ed6 Qz1f24 Qz1c15 Qz17 Qzed6 Qz2ff Qz31f Qz7e Qz461 Qz2fc5 Qz5 Qz1d Qz162 Qz4b Qz2fc6 Qz2e67.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier).


Definition output_location (h:S) ev base off :=
(base=ev /\off=112) \/ (receipt_root h base /\off=32).

Lemma creation_pair_cell (h:S) ev rec second base off:
output_location h ev base off ->
mapped h ->Scratch h ->frame_record ev ->w2n rec+104<=w2n ev ->
pair_rule(creation_prefix second)h(launch_cell h ev rec base off).
Proof.
intros Loc M Layout Fe Gap.
apply pair_from_output;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(heap_next hp size)).
{ destruct I as((_ & _ & h0 & fp & sp & (Hp & _) & _ & Top & _) & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(creation_scratch h en second _ M Layout Visit)as ScratchE.
destruct(writer_destination en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind & Dest).
set(e:=set_locals ls(dec_clock en))in *.
assert(Ptr:heap_ptr_at e(heap_next hp size)).
{ change(heap_ptr_at en(heap_next hp size));unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Post:fresh_output x z hp(heap_next hp size)).
{ refine(writer_fresh x e z hp size b val P Cap Room Mem Gl D B Run _).
destruct Kind as[(-> & _ & ->)|(-> & [(_ & ->)|(_ & ->)])].
- refine(salt_cells e z hp val (proj1 Me) Dest _ Run).
change(w2n hp+32<=w2n(heap_next hp(n2w 32)))in Room.
change(w2n heap_limit)with scratchStart in Cap;lia.
- exact(create_output_frame e z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run).
- exact(create2_output_frame e z hp (heap_next hp(n2w 24)) val Me ScratchE Ptr ltac:(unfold heap_next;apply aligned_align) Room Cap Dest Run). }
split;[exact(fresh_output_light x z h ev rec hp(heap_next hp size)Fe Gap Post(proj1 I))|].
rewrite <-(proj2 I);unfold gas_cell.
destruct Loc as[(-> & ->)|(Root & ->)].
- apply(fresh_high _ _ _ _ Post).
destruct Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(proj1 I)as(_ & _ & h0 & fp & sp & (Hp & _) & _ & Top & _).
unfold heap_ptr_at in P;rewrite Hp in P;injection P as ->.
destruct(creation_output_room h en second base f args size b _ M Root Kind Visit Ptr Top)as(Lo & Hi).
exact(fresh_low _ _ _ _ Post _ Lo Hi).
Qed.

Lemma creation_pair_target (h:S) ev rec second:
mapped h ->Scratch h ->frame_record ev ->w2n rec+104<=w2n ev ->
pair_rule(creation_prefix second)h(launch_target h ev rec).
Proof. exact(creation_pair_cell h ev rec second ev 112 (or_introl(conj eq_refl eq_refl))). Qed.

Lemma creation_prefix_cell base off (start e y o:state 64 HostMemory.HostMemory) (second:bool) ev rec r:
launch_location ev base off ->panSem.code start=guest_table ->
reached Qz1d.entry_call start(function_body(if second then guestFn_op_create2 else guestFn_op_create))e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,second=false /\f=strlit "get_account" ->calls_here site f args ->
preserves_invocation(creation_prefix second)e(launch_cell o ev rec base off)site f args) ->
pair_rule(creation_prefix second)e(launch_cell o ev rec base off) ->
launch_cell o ev rec base off e ->evaluate(creation_prefix second,e)=(r,y) ->launch_flow r ->
launch_cell o ev rec base off y.
Proof.
intros Loc Cs Root M Fe Gap Writers Pair Ie Run Flow.
assert(Scan:forall n q,checked_extra_effects(pair_store second n)(effect_function(pair_boundary second)5)q=true ->
preserves_phrase(creation_prefix second)e(launch_cell o ev rec base off)q).
{ intros n;induction n using lt_wf_ind;intros q Check.
refine(marked_target_phrase_at base off start e o _ ev rec create_mark _ _ _ Check Cs Root M Fe Gap Loc _ _ _).
3:{ intros part Sp Off Same.
destruct(pair_store_inv _ _ _ Sp Off)as(fuel & k & size & f & args & tail & E & -> & Fill & Next).
exact(Pair k size f args tail Fill Same(H fuel ltac:(lia) tail Next)). }
all: intros site f args B;unfold pair_boundary in B.
- intros W Ne Here;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R].
+ unfold create_rd in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W.
+ apply orb_true_iff in R as[Ex|Extra];[apply bool_decide_spec in Ex;contradiction|apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;exact(Writers site f args (conj Off Eq) Here)].
- intros No Here;rewrite No in B;cbn[andb]in B;rewrite orb_false_l in B.
apply orb_true_iff in B as[R|R].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold create_rd in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity. }
refine(reader_invocation _ e (launch_cell o ev rec base off)f Ar _ M site args Here).
intros x z E _ _ (Live & Slot);split;[exact(rjbL_data o x z ev rec E Live)|unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact Slot].
+ apply orb_true_iff in R as[Ex|Extra];[apply bool_decide_spec in Ex;subst f;discriminate No|apply andb_true_iff in Extra as[Off Eq];apply negb_true_iff in Off;apply bool_decide_spec in Eq;exact(Writers site f args (conj Off Eq) Here)].
}
exact(Scan 2%nat _ (pairs_checked second) e r y(reached_root _ _)Ie Run Flow).
Qed.

Lemma creation_prefix_target (start e y o:state 64 HostMemory.HostMemory) (second:bool) ev rec r:
panSem.code start=guest_table ->
reached Qz1d.entry_call start(function_body(if second then guestFn_op_create2 else guestFn_op_create))e ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->
(forall site f args,second=false /\f=strlit "get_account" ->calls_here site f args ->
preserves_invocation(creation_prefix second)e(launch_target o ev rec)site f args) ->
pair_rule(creation_prefix second)e(launch_target o ev rec) ->
launch_target o ev rec e ->evaluate(creation_prefix second,e)=(r,y) ->launch_flow r ->
launch_target o ev rec y.
Proof. exact(creation_prefix_cell ev 112 start e y o second ev rec r (or_introl(conj eq_refl eq_refl))). Qed.
End Qz2fc7.

Module Qz2fc8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2324 Qz3 Qz2f12 Qz2f1b Qz436 Qz1bf Qze5 Qz400 Qz1cab Qz45f Qz2ed6 Qz17 Qzdfe Qz2fb4 Qz60f Qz7e Qz2fb1 Qz2fc7 Qz1a3 Qz5 Qz1d Qz2f3f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_setup_pointer input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
launch_target e ev rec pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
refine(creation_prefix_target start e pre e d ev rec r C Root M Fr Gap _
(creation_pair_target e ev rec d M Scratch Fr Gap) (conj(proj1 Seed)eq_refl) Run Flow).
intros site f args (-> & ->) Here.
refine(above_target _ e e ev rec site _ args Fr _).
refine(readable_above_anch input ctxt s0 k lower a u e e ev rec create_mark (function_body guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt Hit Enter.
destruct Seed as(I & (Idx & Target) & _).
exact(creation_runtime start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target Hit Here Enter).
Qed.
End Qz2fc8.

Module Qz2fc9.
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
Import asm.
Import Qz2a0 Qz47e Qzdb Qz3 Qz253 Qz254 Qz1403 Qz13ce Qzd91 Qze5 Qz4d Qz7f Qzd8a Qz1c32 Qz1c35 Qz45b Qz1f24 Qz17 Qz47f Qz2ff Qz2e4 Qz2fc5 Qz46 Qz2e58 Qz2d7 Qz1c31 Qz5 Qz1b14 Qz96d Qz1c3c Qz64.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.

Lemma launch_refund_apart ev base off i:
frame_record ev ->launch_location ev base off ->i<=232 ->i<>112 ->
(base+n2w off)%w<>(ev+n2w i)%w.
Proof.
intros (Floor & Roof & _) [(-> & ->)|Low] I Ne E.
- apply offset_equal in E;change(dimword 64)with 18446744073709551616 in *;lia.
- change(scratchStart<=w2n ev)in Floor;change scratchEnd with 2965299200 in Roof.
rewrite E,frame_slot_offset in Low by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma optional_refund_pointer {F} base off (s t:state 64 F) ev:
mapped s ->frame_record ev ->launch_location ev base off ->active_child s ev ->
evaluate(refund_if_charged,s)=(None,t) ->gas_cell t base off=gas_cell s base off.
Proof.
intros M Fr Loc Ev Run.
rewrite evaluate_eqn in Run;cbn[refund_if_charged evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(function_body guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(unary_return s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i [64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(scalar_frame_access s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(refund_frame_credit entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(load_cell_word entry ev 64)(load_cell_word entry ev 72)(load_cell_word entry ev 192)Call)as(_ & _ & _ & Other).
unfold gas_cell;apply Other;apply(launch_refund_apart ev base off _ Fr Loc);lia.
Qed.

Lemma reject_branch_pointer {F} base off (s t:state 64 F) ev rec r:
mapped s ->frame_record ev ->launch_location ev base off ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(reject_branch,s)=(r,t) ->finish_or_error r ->gas_cell t base off=gas_cell s base off.
Proof.
intros M Fr Loc Gap Stack Run Flow.
assert(Is:bank_words s s ev rec)by exact(conj Stack(fun _ _=>eq_refl)).
rewrite reject_refund_shape in Run.
assert(Parts:exists u v w,evaluate(refund_slot 64 "gas",s)=(None,u) /\
evaluate(refund_slot 72 "reservoir",u)=(None,v) /\evaluate(refund_if_charged,v)=(None,w) /\
evaluate(reject_push_tail,w)=(r,t)).
{ destruct r as[[| | | |rv|tag rv|evt]|];try contradiction Flow.
- destruct(returning_sequence(refund_slot 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(returning_sequence(refund_slot 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & End).
destruct(returning_sequence refund_if_charged _ _ _ _ eq_refl End)as(w & Cond & Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(quiet_before_throw(refund_slot 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(quiet_before_throw(refund_slot 72 "reservoir")_ u t rv(proj1(mapped_preserved _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(quiet_before_throw refund_if_charged _ v t rv(proj1(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M)))ltac:(vm_compute;reflexivity) End)as(w & Cond & Push).
exists u,v,w;exact(conj A(conj B(conj Cond Push))). }
destruct Parts as(u & v & w & A & B & Cond & Push).
pose proof(light_refund_store_keep s u s ev rec(gas_addr(strlit "ev")64)(Op Add[gas_load(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(light_refund_store_keep u v s ev rec(gas_addr(strlit "ev")72)(Op Add[gas_load(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(mapped_preserved _ _ _ _ B(mapped_preserved _ _ _ _ A M))as Mv.
pose proof(light_optional_refund_keep v w s ev rec Mv Fr Gap Iv Cond)as Iw.
destruct(launch_cell_slot w ev rec base off Fr Gap(proj1 Iw) Loc)as(Cls & _ & Words & Apart & _).
assert(Ptr:gas_cell t base off=gas_cell w base off)by
exact(stack_phrase_kept _ w t ev rec 2 _ _ reject_push_effect (mapped_preserved _ _ _ _ Cond Mv) Fr Gap Words Apart Cls Push ltac:(destruct r;exact Flow ||contradiction)).
rewrite Ptr.
rewrite(optional_refund_pointer base off v w ev Mv Fr Loc (proj1(proj1(proj1 Iv))) Cond).
destruct(refund_effect _ _ _ _ A)as(e & reg & g & Act & Amt & Reg & Total & Keep).
destruct(refund_effect _ _ _ _ B)as(e' & _ & _ & Act' & _ & _ & _ & Other).
pose proof(proj1(proj1 Stack))as Ev;unfold active_child in Ev;rewrite Ev in Act;injection Act as <-.
rewrite (proj2(store_keeps_bindings _ _ _ _ A)),Ev in Act';injection Act' as <-.
unfold gas_cell;rewrite Other,Keep by(apply(launch_refund_apart ev base off _ Fr Loc);lia);reflexivity.
Qed.

Theorem rejected_generic_pointer {F} base off (s t:state 64 F) ev rec flag:
mapped s ->frame_record ev ->launch_location ev base off ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
evaluate(begin_generic,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
gas_cell t base off=gas_cell s base off.
Proof.
intros M Fr Loc Gap Sx Run Reject.
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).
destruct(rejected_call_before_message s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero & u & last & At & Branch & End & Gl & Mem).

pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:bank_words s u ev rec).
{ apply(light_refund_keep s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[refund_frame_fields List.In]in *;tauto. }
pose proof(reject_branch_pointer base off u last ev rec _ Mu Fr Loc Gap(proj1 Iu)Branch Logic.I)as K.
unfold gas_cell in *;rewrite(f_equal (@memory 64 _)End:memory t=memory last),K.
apply Mem;intros i In;destruct In as[<-|[<-|[<-|[]]]];apply(launch_refund_apart ev base off _ Fr Loc);lia.
Qed.
End Qz2fc9.

Module Qz2fca.
Import Qz2fc5 Qz2fc9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz461 Qz1bbd Qzdb Qz3 Qz95d Qz1 Qz46 Qze5 Qz4c Qz2bf Qz1ca7 Qz1ca9 Qz1ca5 Qz45f Qz1f26 Qz1f25 Qz1f28 Qz17 Qz481 Qzed6 Qz2ff Qz7e Qz51 Qz2e58 Qz484 Qz5 Qz1b14 Qz1a2 Qz8c.
Import Qz31f.
Import Qz1c15 Qz464 Qzed7 Qzdff Qz195d Qz1233 Qz100d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Lemma retclear_pointer_at {F} base off (x z o:state 64 F) ev rec r:
mapped x ->frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->qbb o ev rec x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->launch_flow r ->
gas_cell z base off=gas_cell x base off.
Proof.
intros Mx Fe Gap Loc((Sx & Ox) & Bx) Run Flow.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@avoids_evm_error F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(evm_error_free_sound _(evm_safe_callee_sound 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qz8c.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(ordinary_call_exit _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(function_body guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(clear_return_footprint entry u ev empty out ltac:(unfold has_word;cbn[set_locals locals];vm_compute;reflexivity) Ev Empty Body)as(G & Keep) end.
unfold gas_cell;apply Keep;intros i In.
apply(launch_refund_apart ev base off i Fe Loc);cbn in In;intuition lia.
Qed.

Definition reject_special(p:prog 64):bool:=retclear_site p ||match p with panLang.Store a e=>slot_write[64;72;184]a e |_=>false end.

Definition pointer_bank_at {F} base off (s o:state 64 F) ev rec(x:state 64 F):=
qbb o ev rec x /\gas_cell x base off=gas_cell s base off.

Lemma checked_rejection_pointer_at {F} base off (s t o:state 64 F) ev rec stmt r bound:
checked_extra_effects reject_special bound stmt=true ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->qbb o ev rec s ->
(forall site f args,bound f=true ->call_rbnd f=false ->calls_here site f args ->
preserves_lexical_invocation stmt s(pointer_bank_at base off s o ev rec)site f args) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->pointer_bank_at base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Extra Run Flow.
set(Q:=fun x=>qbb o ev rec x /\gas_cell x base off=gas_cell s base off).
assert(T:forall x z,memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _ (H & Slot);split;[exact(qbb_data o x z ev rec E H)|unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Same:forall x z,memory_globals z=memory_globals x ->Q x ->Q z)
by(intros x z E (H & Slot);split;[exact(qbb_data o x z ev rec E H)|unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact Slot]).
assert(Calls:forall site f args,writes_or_reads bound f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s Q site f args).
{ intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply lexical_invocation_from_reached;exact(reader_invocation stmt s Q f Ar T M site args Here). }
destruct(call_rbnd f)eqn:B.
2:{ exact(Extra site f args Reg B Here). }
intros x p ls rt r0 z Route (Ix & Slot) Enter Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
unfold call_rbnd in B;apply Bool.orb_true_iff in B as[Stack|Credit].
+ split;[exact(stack_inv_q _ s o ev rec site f args M Fe Gap Stack Here x p ls rt r0 z At Ix Enter Body Fl)|].
destruct(launch_cell_slot x ev rec base off Fe Gap(proj1(proj1 Ix)) Loc)as(Cls & _ & Cell).
exact(eq_trans(proj2(proj2(packet_stack_writer _ s ev rec _ _ M Fe Gap Cls site f args Stack Here x p ls rt r0 z At Cell Enter Body Fl)))Slot).
+ apply bool_decide_spec in Credit;subst f.
split;[exact(credit_inv_light _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)credit_lookup Look)as ->.
rewrite <-Slot;unfold gas_cell.
apply(slot3_body_keep (set_locals ls(dec_clock x))z ev _ [strlit "min"] r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Body).
intros i I;apply(launch_refund_apart ev base off i Fe Loc);cbn in I;intuition lia.
}
refine(lexical_phrase_check stmt s Q Same (fun p=>reject_special p || arithmetic_read_only(arithmetic_reader 5)p) _ _ Calls stmt Check s r t(lr0 _ _)(conj Init eq_refl)Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
apply orb_true_iff in Kind as[Sp|Read].
2:{ exact(Same x z(arithmetic_read_only_sound _(arithmetic_reader_sound 5)q Read x z r0(proj1(path_mapped _ _ _ _ M At))Body)Full). }
destruct Full as(Ix & Slot).
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold reject_special in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+ apply retclear_shape in Rc;subst q.
exact(conj(retclear_light_r x z o ev rec r0 Mx Fe Gap Ix Body Fl)(eq_trans(retclear_pointer_at base off x z o ev rec r0 Mx Fe Gap Loc Ix Body Fl)Slot)).
+ destruct q;try discriminate Sp.
split;[exact(store_light_q x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)|].
rewrite <-Slot;unfold gas_cell.

pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of Body with evaluate(panLang.Store ?a ?v,_)=_ =>
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x v)as[w|]eqn:V;try(injection E as <- <-;cbn in Fl;contradiction) end.
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _.
destruct(checked_slot_word _ _ _ x ev dst w Sp (proj1(proj1(proj1(proj1 Ix)))) A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Body)));apply(launch_refund_apart ev base off i Fe Loc);cbn in In;intuition lia.
Qed.

Lemma insufficient_pointer_at {F} base off (s t o:state 64 F) ev rec stmt r:
(stmt=cc_reject \/stmt=call_reject) ->mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->qbb o ev rec s ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->gas_cell t base off=gas_cell s base off.
Proof.
intros Kind M Fe Gap Loc Init Run Flow.
assert(Check:checked_extra_effects reject_special call_rbnd stmt=true)
by(destruct Kind as[->| ->];vm_compute;reflexivity).
refine(proj2(checked_rejection_pointer_at base off s t o ev rec stmt r call_rbnd Check M Fe Gap Loc Init _ Run Flow)).
intros site f args On Off;congruence.
Qed.

Definition pointer_bank {F}(s o:state 64 F) ev rec:=pointer_bank_at ev 112 s o ev rec.
End Qz2fca.

Module Qz2fcb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz464 Qz1bbd Qzdb Qz1cad Qz46 Qze5 Qz248 Qz1ca7 Qz1ca9 Qz45f Qz1f25 Qz1f28 Qz1c15 Qz17 Qzed6 Qz2ff Qz48b Qz31f Qz461 Qz2fca Qz5 Qz1a2.
Import Qz1233 Qz2e57 Qz100d Qz2fc5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Lemma creation_pointer_checks:
checked_extra_effects reject_special(create_direct create_get)(before_mark gc_m1 gc_body)=true /\
checked_extra_effects reject_special(create_direct (fun _=>false))gc_rej1=true /\
checked_extra_effects reject_special(create_direct create_reads)(before_mark gc_m2 gc_rest1)=true /\
checked_extra_effects reject_special(create_direct create_inc)gc_col=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma creation_checked_pointer_at {F} base off(s t o:state 64 F) ev rec stmt r writers:
checked_extra_effects reject_special(create_direct writers)stmt=true ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->qbb o ev rec s ->
(forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation stmt s(pointer_bank_at base off s o ev rec)site f args) ->
evaluate(stmt,s)=(r,t) ->launch_flow r ->pointer_bank_at base off s o ev rec t.
Proof.
intros Check M Fe Gap Loc Init Writers Run Flow.
refine(checked_rejection_pointer_at base off s t o ev rec stmt r (create_direct writers) Check M Fe Gap Loc Init _ Run Flow).
intros site f args B Ex Here.
unfold call_rbnd in Ex;apply orb_false_iff in Ex as[Stack Credit].
unfold create_direct in B;rewrite Stack,Credit in B;rewrite !orb_true_iff in B.
destruct B as[[[[Bad|Lt]|Cg]|Bad]|Wr];try discriminate Bad.
- apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply lexical_invocation_from_reached;refine(reader_invocation stmt s (pointer_bank_at base off s o ev rec) _ Ar _ M site args Here).
intros x z E _ _ (H & Slot);split;[exact(qbb_data o x z ev rec E H)|unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact Slot].
- apply bool_decide_spec in Cg;subst f.
apply lexical_invocation_from_reached;intros x p ls rt r0 z At (Ix & Slot) Enter Body Fl.
split;[exact(charge_inv_q _ s o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1ca7.charge_lookup Look)as ->.
rewrite <-Slot;unfold gas_cell.
apply(slot3_body_keep (set_locals ls(dec_clock x))z ev _ state_charge_leaves r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I E;destruct Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
destruct Loc as[(-> & ->)|Low].
+ apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[]]]];rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ assert(H:w2n ev<=w2n(ev+n2w i)%w)by(destruct I as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia).
apply(f_equal w2n)in E;lia.
- exact(Writers site f args Wr Here).
Qed.
End Qz2fcb.

Module Qz2fcc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2c8 Qzd95 Qz1bbd Qzdb Qz1cad Qz1569 Qze5 Qz248 Qz45b Qz1c13 Qz45f Qz1f25 Qz1f28 Qz191 Qz17 Qzed6 Qz2ff Qz31f Qz7e Qz461 Qz50 Qz2fcb Qz2fca Qz1a3 Qz5 Qz1c3a.
Import Qz1233 Qz2e57 Qz2fc5.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Section Creation.
Context {F:Type} (base:word 64) (off:N)(en o:state 64 F)(ev rec:word 64).
Local Abbreviation Inv:=(pointer_bank_at base off en o ev rec).
Definition bank_calls p (s:state 64 F) (writers:mlstring->bool):=
forall site f args,writers f=true ->calls_here site f args ->
preserves_lexical_invocation p s(pointer_bank_at base off s o ev rec)site f args.

Definition creation_bank_writers:=
bank_calls(before_mark gc_m1 gc_body)en create_get /\
(forall s,reached gc_body en gc_col s ->bank_calls gc_col s create_inc) /\
(forall s,reached gc_body en gc_rest1 s ->bank_calls(before_mark gc_m2 gc_rest1)s create_reads).

Hypotheses (M:mapped en)(Fe:frame_record ev)(Gap:w2n rec+104<=w2n ev)(Loc:launch_location ev base off).

Lemma creation_piece s t p r writers:
checked_extra_effects reject_special(create_direct writers)p=true ->
mapped s ->bank_calls p s writers ->
Inv s ->evaluate(p,s)=(r,t) ->launch_flow r ->Inv t.
Proof.
intros Check Ms Sites (Bank & Slot) Run Flow.
destruct(creation_checked_pointer_at base off s t o ev rec p r writers Check Ms Fe Gap Loc Bank Sites Run Flow)as(Q & E).
exact(conj Q(eq_trans E Slot)).
Qed.

Lemma creation_stage p mark c a b (s t:state 64 F) r first arm:
prefix_target mark [] p=Some(Seq(If c a panLang.Skip)b) ->
checked_extra_effects reject_special(create_direct first)(before_mark mark p)=true ->
checked_extra_effects reject_special(create_direct arm)a=true ->
bank_calls(before_mark mark p)s first ->(forall u,reached gc_body en a u ->bank_calls a u arm) ->
reached gc_body en p s ->Inv s ->evaluate(p,s)=(r,t) ->finish_or_error r ->
Inv t \/exists m last,reached gc_body en b m /\Inv m /\evaluate(b,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros Cut K L Start ArmSites Root Is Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c a panLang.Skip)b)u p s /\
reached gc_body en(Seq(If c a panLang.Skip)b)u /\evaluate(Seq(If c a panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _ Root Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- exact(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Prefix:forall y v,evaluate(before_mark mark p,s)=(v,y) ->launch_flow v ->Inv y).
{ intros y v E G;exact(creation_piece s y _ v first K Ms Start Is E G). }
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u & last & Path & Site & Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
destruct(Prefix pre None Exec Logic.I)as(Ipre & Slot).
assert(Iu:Inv u).
{ split;[exact(qbb_data o pre u ev rec(eq_sym Data)Ipre)|].
unfold gas_cell;rewrite <-(f_equal fst Data:memory pre=memory u);exact Slot. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c a panLang.Skip,u)=(v,m) ->launch_flow v ->Inv m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try (injection E as <- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(creation_piece u m _ v arm L (path_mapped _ _ _ _ M Site) (ArmSites u SiteB) Iu E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;destruct(Arm last r Test Go)as(Bank & E).
split;[exact(qbb_frame o last t ev rec Exit Bank)|].
unfold gas_cell;rewrite(f_equal memory Exit:memory t=memory last);exact E.
Qed.

Theorem creation_to_nonce_at t r:
creation_bank_writers -> qbb o ev rec en ->evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
Inv t \/exists m last,reached gc_body en gc_rest2 m /\Inv m /\
evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros (Get & Inc & Reads) Seed Run Flow.
destruct creation_pointer_checks as(K1 & K2 & K3 & K4).
destruct gc_cut1 as(C1 & S1);rewrite S1 in C1.
destruct gc_cut2 as(C2 & S2);rewrite S2 in C2.
destruct(creation_stage _ _ _ _ _ en t r _ (fun _=>false) C1 K1 K2 Get (fun x _ site f args N=>False_rect _ (Bool.diff_false_true N)) (reached_root _ _)(conj Seed eq_refl)Run Flow)
as[Done|(m & last & Visit & Im & Rest & Exit)];[now left|].
destruct(creation_stage _ _ _ _ _ m last r _ _ C2 K3 K4 (Reads m Visit) Inc Visit Im Rest Flow)
as[(B & Slot)|(u & z & Hit & Iu & Body & Final)].
- left;split;[exact(qbb_frame o last t ev rec Exit B)|].
unfold gas_cell;rewrite(f_equal memory Exit:memory t=memory last);exact Slot.
- right;exists u,z;exact(conj Hit(conj Iu(conj Body(eq_trans Exit Final)))).
Qed.
End Creation.

Definition creation_to_nonce {F}(en o:state 64 F) ev rec M Fe Gap :=
creation_to_nonce_at ev 112 en o ev rec M Fe Gap (or_introl(conj eq_refl eq_refl)).
End Qz2fcc.

Module Qz2fcd.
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
Import HostMemory.
Import extra.
Import Qz3 Qz1cad Qz2e57 Qz2ee8 Qz2ee9 Qz2eea Qz2fb9 Qz2fbb Qz2ef2 Qz2fbf Qz2fc0 Qz1bf Qze5 Qz45b Qz1f25 Qz1f28 Qz1f2a Qz17 Qz946 Qz944 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz2fcc Qz2fca Qz1233 Qz1a3 Qz5 Qz100d Qz1d Qz2f5c Qz1a2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma bank_increment_nonce input ctxt s0 k lower (a u h o:S) ev rec body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "increment_nonce")args ->
direct_seed (body) h(strlit "increment_nonce") nonce_seed ->
preserves_lexical_invocation(body)h(pointer_bank h o ev rec)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route (Ix & Slot) Enter Body Fl.
split;[exact(direct_increment_nonce input ctxt s0 k lower a u h o ev rec body site args
D U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl)|].
pose proof(lreach_reached _ _ _ _ Route)as At.
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rd At)(call_site_child x site _ args p ls rt Here Enter))as Rp.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Rp DRun Body)as Bound.
assert(Low:lower<=clock z)by lia.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(nonce_room (Some h) input ctxt s0 k a _ z o ev rec rv lower D Site Rp U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(qbb_data o x _ ev rec eq_refl Ix) Slot).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl).
Qed.

Theorem creation_sources_to_nonce input ctxt s0 k lower (a u en o t:S) ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_sources92 ev en ->
qbb o ev rec en ->evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
pointer_bank en o ev rec t \/exists m last,reached gc_body en gc_rest2 m /\pointer_bank en o ev rec m /\
evaluate(gc_rest2,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros D start U P Site R Body Low Me Fr Gap (Get & Inc & Others) Init Run Flow.
refine(creation_to_nonce en o ev rec Me Fr Gap t r _ Init Run Flow).
split;[|split].
- intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
exact(room_get_account (Some en) input ctxt s0 k lower a u en o ev rec gc_m1 gc_body site args
D U P Site R Body Low Me Fr Gap Here Get).
- intros s Rs site f args Name Here;unfold create_inc in Name;apply bool_decide_spec in Name;subst f.
exact(bank_increment_nonce input ctxt s0 k lower a u s o ev rec gc_col site args
D U P Site (reached_trans _ _ _ _ _ _ R Rs) Body Low (path_mapped _ _ _ _ Me Rs) Fr Gap Here (Inc s Rs)).
- intros s Rs site f args Name Here.
destruct(Others s Rs)as(Warm & Alive & Deploy).
pose proof(path_mapped _ _ _ _ Me Rs)as Ms.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+ apply bool_decide_spec in W;subst f.
exact(creation_warm_room (Some s) s o ev rec site args Ms Fr Gap Warm Here).
+ apply bool_decide_spec in A;subst f.
exact(room_alive (Some s) input ctxt s0 k lower a u s o ev rec gc_m2 gc_rest1 site args
D U P Site (reached_trans _ _ _ _ _ _ R Rs) Body Low Ms Fr Gap Here Alive).
+ apply bool_decide_spec in B;subst f.
exact(room_account_deployable (Some s) input ctxt s0 k lower a u s o ev rec gc_m2 gc_rest1 site args
D U P Site (reached_trans _ _ _ _ _ _ R Rs) Body Low Ms Fr Gap Here Deploy).
Qed.
End Qz2fcd.

Module Qz2fce.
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
Import HostMemory.
Import extra.
Import Qz2c8 Qzd95 Qz17dc Qz1bbd Qzdb Qz1cad Qz2e57 Qz2ee8 Qz2eea Qz1f27 Qz2eee Qz2ef2 Qz1bf Qze5 Qz248 Qz45b Qz1c13 Qz45f Qz1f25 Qz1f28 Qz191 Qz17 Qz2ff Qz60f Qz7e Qz50 Qz2fcb Qz2fcd Qz2fca Qz1a3 Qz5 Qz1d Qz1c3a Qz2f5c Qz2fc5 Qz2fcc.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).

Lemma tail_pointer_check:
checked_extra_effects reject_special(create_direct tail_effect)prefix=true.
Proof. vm_compute;reflexivity. Qed.

Lemma start_child_no_return (w last:S) ret:
evaluate(sc_call,w)<>(Some(panSem.Return ret),last).
Proof.
unfold sc_call;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|];[|discriminate].
destruct(clock w=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(p,_))as[[res|]z];[destruct res|];try discriminate.
destruct(negb _);discriminate.
Qed.

Definition creation_launch_bank_at base off (en o t:S) ev rec r:=
exists h z w last v,reached gc_body en gc_rest2 h /\qbb o ev rec h /\state_frame t=state_frame z /\
evaluate(gc_rest2,h)=(r,z) /\reached gc_rest2 h sc_call w /\pointer_bank_at base off en o ev rec w /\
evaluate(sc_call,w)=(v,last) /\state_frame t=state_frame last /\
((v=None /\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r /\exists err,r=Some(Exception(strlit "EvmErr")err))).

Definition creation_launch_bank (en o t:S) ev rec r:=creation_launch_bank_at ev 112 en o t ev rec r.

Theorem creation_launch_cell base off (en o t:S) ev rec r:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->
(pointer_bank_at base off en o ev rec t \/exists h z,reached gc_body en gc_rest2 h /\pointer_bank_at base off en o ev rec h /\
evaluate(gc_rest2,h)=(r,z) /\state_frame t=state_frame z) ->
(forall h,reached gc_body en gc_rest2 h ->bank_calls base off o ev rec prefix h tail_effect) ->
finish_or_error r ->
pointer_bank_at base off en o ev rec t \/creation_launch_bank_at base off en o t ev rec r.
Proof.
intros Me Fr Gap Loc Step0 Sites Flow.
destruct Step0 as[Done|(h & z & At & (Bank & Slot) & Rest & Exit)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->launch_flow v ->pointer_bank_at base off en o ev rec pre).
{ intros pre v Prefix Good.
assert(Step:pointer_bank_at base off h o ev rec pre).
{ refine(creation_checked_pointer_at base off h pre o ev rec _ v tail_effect tail_pointer_check Mh Fr Gap Loc Bank (Sites h At) Prefix Good). }
exact(conj(proj1 Step)(eq_trans(proj2 Step)Slot)). }
assert(Cases:evaluate(prefix,h)=(r,z) \/
exists w last,caller_path sc_mark (Seq sc_call(panLang.Return(panLang.Const(n2w 1)))) w gc_rest2 h /\
reached gc_body en (Seq sc_call(panLang.Return(panLang.Const(n2w 1)))) w /\
evaluate(Seq sc_call(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(checked_prefix_path _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w & last & Path & Visit & _ & Bind).
right;exists w,last;auto.
- exact(throwing_prefix_path _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w & last & Path & Visit & Bind)].
{ left;assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
destruct(Check z r Early Go)as(B & E);split;[exact(qbb_frame o z t ev rec Exit B)|].
unfold gas_cell;rewrite(f_equal memory Exit:memory t=memory z);exact E. }
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z' & Back & Final);rewrite Rest in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
destruct(Check pre None Exec Logic.I)as(Ipre & Saved).
assert(Iw:pointer_bank_at base off en o ev rec w).
{ split;[exact(qbb_data o pre w ev rec(eq_sym Data)Ipre)|].
unfold gas_cell;rewrite <-(f_equal fst Data:memory pre=memory w);exact Saved. }
pose proof(reached_child _ _ _ _ _ _ (cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;unfold creation_launch_bank_at;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Ret)|(_ & Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as <- <-;
try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+ exfalso;exact(start_child_no_return w last ret Test).
+ change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.

Theorem creation_launch_or_kept input ctxt s0 k lower (a u en o t:S) ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_sources92 ev en ->
(forall h,reached gc_body en gc_rest2 h ->direct_seed prefix h(strlit "increment_nonce") nonce_seed) ->
qbb o ev rec en ->evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
pointer_bank en o ev rec t \/creation_launch_bank en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Sources Tail Init Run Flow.
refine(creation_launch_cell ev 112 en o t ev rec r Me Fr Gap (or_introl(conj eq_refl eq_refl))
(creation_sources_to_nonce input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low Me Fr Gap Sources Init Run Flow) _ Flow).
intros h At.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(path_mapped _ _ _ _ Me At)as Mh.
intros site f args Name Here;unfold tail_effect,create_inc in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(tail_nonce_room (Some h) input ctxt s0 k lower a u h o ev rec site args D U P Site Rh Body Low Mh Fr Gap Here(Tail h At)).
- exact(room_child_message (Some h) input ctxt s0 k lower a u h o ev rec sc_mark gc_rest2 site args D U P Site Rh Body Low Fr Gap Here).
Qed.
End Qz2fce.

Module Qz2fcf.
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
Import HostMemory.
Import extra.
Import Qz2324 Qzdb Qz1cad Qz2f40 Qz2ef5 Qz1f27 Qz2eee Qz1bf Qze5 Qz45b Qz45f Qz1f28 Qz2ed6 Qz17 Qz2ff Qz60f Qz7e Qz50 Qz2fce Qz2fca Qz1a3 Qz5 Qz1d Qz2f3f Qz2f5c.
Import Qz1f25.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_pointer_context (d:bool)(e:S) ev rec :=
inputs92 d e ev rec /\
(forall h,reached(creation_handler d)e gc_rest2 h ->
forall w last ex,tail_active h ->reached gc_rest2 h sc_call w ->
evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->indexed_start w) /\
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
launch_target e ev rec pre).

Definition normal_creation_call d (e t:S) ev rec r:=
r=Some(panSem.Return(ValWord(n2w 1))) /\
exists h z w last,reached(creation_handler d)e gc_rest2 h /\qbb e ev rec h /\state_frame t=state_frame z /\
evaluate(gc_rest2,h)=(r,z) /\reached gc_rest2 h sc_call w /\pointer_bank e e ev rec w /\
evaluate(sc_call,w)=(None,last) /\state_frame t=state_frame last.

Theorem creation_run_parent input ctxt s0 k lower (a u e en t:S) d ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->reached(creation_handler d)e gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_pointer_context d e ev rec ->
evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
pointer_bank e e ev rec t \/normal_creation_call d e t ev rec r.
Proof.
intros D start U P Site Handler At Body Low Me Fr Gap ((G & Tail) & Seeds & Setup) Run Flow.
destruct(generic_entry_prefix d e en (proj1 Me) At)as(pre & Exec & Eq).
destruct(Setup pre None Exec Logic.I)as((Banks & Buffer & _) & Entry).
pose proof(qbb_frame e pre en ev rec Eq(conj Banks Buffer))as Init.
assert(Slot:gas_cell en ev 112=gas_cell e ev 112).
{ unfold gas_cell;rewrite(f_equal memory Eq:memory en=memory pre);exact Entry. }
pose proof(reached_trans _ _ _ _ _ _ Handler At)as R.
destruct(creation_launch_or_kept input ctxt s0 k lower a u en e t ev rec r D U P Site R Body Low
(path_mapped _ _ _ _ Me At) Fr Gap (G en At)
(fun h V=>proj1(Tail h(reached_trans _ _ _ _ _ _ At V))) Init Run Flow)
as[(Bt & End)|(h & z & w & last & v & V & Hbank & Zframe & Rest & Call & (Bw & Ptr) & Test & Exit & Cases)].
{ left;exact(conj Bt(eq_trans End Slot)). }
pose proof(reached_trans _ _ _ _ _ _ At V)as Rh.
destruct Cases as[(-> & Ret)|(-> & ex & ->)].
- right;split;[exact Ret|];exists h,z,w,last.
exact(conj Rh(conj Hbank(conj Zframe(conj Rest(conj Call(conj(conj Bw(eq_trans Ptr Slot))(conj Test Exit))))))).
- destruct(indexed_start_throw_parent input ctxt s0 k lower a u w last e ev rec ex
D U P Site (reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ Rh Call))
Body Low Fr Gap (Seeds h Rh w last ex (ex_intro _ ev(ex_intro _ rec(proj1(proj1 Hbank)))) Call Test) Bw Test)as(B & Keep).
left;split;[exact(qbb_frame e last t ev rec Exit B)|].
unfold gas_cell;rewrite(f_equal memory Exit:memory t=memory last);exact(eq_trans Keep(eq_trans Ptr Slot)).
Qed.
End Qz2fcf.

Module Qz2fd0.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz2ef5 Qz2eee.
Import Qz1ace Qz2082 Qz1f46 Qz2083 BBCall Qz206f BBCopy Qz200f Qz1b68 Qz242d Qz2ef6 Qzcdb Qz1f55 Qz1fc4 Qzdb Qz1cad Qz2f0e Qz2f48 Qz2f13 Qz2f4a Qz2f52 Qz2f4f Qz2f53 Qz2f55 Qz2f57 Qz2f47 Qz2f00 Qz2f45 Qz2eff Qz81 Qz437 Qz13ce Qz436 Qz1bf Qz250 Qz1c5 Qz1c6 Qze5 Qz1c2 Qz7f Qz22 Qz31c Qz13c1 Qz1ba9 Qz1192 Qz2ce8 Qz2c7d Qz1c94 Qz1c95 Qz400 Qz12dd Qz2ed3 Qz1f24 Qzf43 Qz869 Qzf Qz17 Qz2a3 Qz457 Qz12f3 Qz2ff Qz60f Qz10 Qz82 Qz1fed Qz1ecd Qz1b2a Qz7e Qz51 Qz1fd4 Qze8 Qz463 Qz1a3 Qz5 Qz2ce7 Qz2c73 Qz2d6d Qz1fcb Qz1fce Qz1d Qzc Qz1ffa Qze9 Qz2dde Qz2f1d Qz2f22 Qz2f24 Qz2f3d Qz2f3f Qz2f5c Qz2f5e Qz2f5f Qz2084.
Import Qz3 Qz248 Qz473 Qz2f60 Qz2ee8 Qz2eea Qz1f27 Qz50 Qz1f25 Qz5f Qz2070 Qz207a Qz207d Qz2f61 Qz2f7b Qz2f7c Qz2f7d Qz2e3 Qz13a3 Qz2fb8 Qz113c.
Import Qz2f66 Qz23ef Qz2fc1 Qz2fc4 Qz2f40 Qz2eed Qz96b Qz1f28.
Import Qz2f89.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Import Qz2f87 Qz2f88.
Import Qz2fc8 Qz2fcf Qzdb.
Definition watched_launch (watch:option(word 64))(a w:RunState):=
forall anchor,watch=Some anchor ->launch_for w anchor /\gas_cell w anchor 32=gas_cell a anchor 32.

Definition returned_start_at (track:bool) (watch:option(word 64)) (a u:RunState) ev rec :=
exists w mid,watched_launch watch a w /\(track=true ->gas_cell w ev 112=gas_cell a ev 112) /\reached frame_dispatch_call a sc_call w /\qbb a ev rec w /\parent_push_fits w ev /\
launch_index w /\(forall anchor,receipt_contract_site a u anchor ->launch_for w anchor) /\
(exists b,reached frame_dispatch_call a (nonce_tail false)b /\
FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr")) /\
evaluate(sc_call,w)=(None,mid) /\state_frame u=state_frame mid.

Definition returned_start := returned_start_at false None.

Definition creation_tail_publications(start:state 64 HostMemory.HostMemory) lower:=
forall head x y j,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[60;55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
((w2n op=244 \/w2n op=250) ->exists z,launch_success_at a z(w2n op) /\u=set_locals(locals a)z) ->
(w2n op=242 ->exists z,launch_success_cc a z /\u=set_locals(locals a)z) ->
(w2n op=241 ->exists z,launch_success_call a z /\u=set_locals(locals a)z) ->
((w2n op=240 \/w2n op=245) ->exists z,launch_success_create a z(w2n op) /\u=set_locals(locals a)z) ->
(forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp') ->
guest_arenas(dec_clock x) ->List.In(w2n op)[240;245] ->
forall ev rec tail root stack,current_chain x ev rec tail ->executing_stack_state a ev rec ->
nested_frames root stack ((ev,rec)::tail) ->placed_frame_buffer a ev ->
forall z,reached_creation a z ev rec (w2n op) ->u=set_locals(locals a)z ->
returned_start a u ev rec ->child_publication start a a u ev rec tail lower /\creation_address a u.


Theorem creation_handler_facts input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
bb_aw_head start lower ->all_creation103 start lower ->
forall head x y j,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->guest_arenas a ->
forall ev rec,executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer a ev ->
forall d e,w2n op=(if d:bool then 245 else 240) ->
reached frame_dispatch_call a(creation_handler d)e ->
reached Qz1d.entry_call start(creation_handler d)e ->
state_frame e=state_frame a ->(pair_ready d e ev rec /\
forall h,reached(creation_handler d)e gc_rest2 h ->
direct_seed (before_mark sc_mark gc_rest2) h (strlit "increment_nonce") nonce_seed /\
(forall w,reached gc_rest2 h sc_call w ->parent_push_fits w ev)) /\
creation_pointer_context d e ev rec /\
(forall h,reached(creation_handler d)e gc_rest2 h ->tail_active h ->
forall w last v,reached gc_rest2 h sc_call w ->evaluate(gc_rest2,h)=(Some(panSem.Return v),last) ->marked_launch h w).
Proof.
intros D start U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qz22.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(all_selected_from_head_fields input ctxt s0 k lower D M U P AWH Src)as H100.
pose proof(all_selected_before_warm start lower M H100)as H99.
pose proof(all_selections_of_warm input ctxt s0 k lower D M U P H99)as H98.
pose proof(all_selections_of_index start lower M H98)as GS.
pose proof(path_mapped _ _ _ _ M Site)as Ma.

assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.

destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & Ix & Target & Link & Sites).
pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Site)as(block & B & Floor).
fold a in Bs;rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:lower<=clock head)by(pose proof(path_clock_bound _ _ _ _(buffer_prefix_reached head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & msg0 & fence0 & first0 & Mh & RootWarm & Fin & Oth & _).
pose proof(active_warm_prefix_t bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head lower Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(creation_active_slot a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0
(active_warm_frame bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 (dec_clock x) a eq_refl AW) Ex Link)as Init.
destruct(H100 head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)
as(b1 & p1 & rows1 & n1 & bo1 & arr1 & tx1 & log1 & builder1 & msg1 & fence1 & first1 & _ & _ & _ & Both).
intros d e Op Handler Root Ea.
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
destruct(handler_sender_warm input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))))as(Prefix & Sender).
destruct(Sites d e Op Handler Ea)as(G & T).
assert(Le:gas_cell e ev 168=gas_cell e msg 152).
{ change(gas_cell(state_frame e)ev 168=gas_cell(state_frame e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Reads:forall en w,reached(creation_handler d)e gc_body en ->reached gc_body en gc_rest1 w ->
creation_warm_row w ev /\creation_read_entry w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(SourceEntry0 & Warm & Transport & ca & Arg & Owned).
destruct(reads_from_sender input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site
(reached_trans _ _ _ _ _ _ Handler AtG) Body Low (path_mapped _ _ _ _ Me AtG) (Warm Le) Rw)as(Row & Make).
exact(conj Row(Make ca Arg Owned (Transport(warm_link_data a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(creation_handler d)e gc_body en ->reached gc_body en branch t ->
(branch=gc_col \/branch=gc_rest2) ->nonce_sender t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(nonce_path_sender input ctxt s0 k lower a u en t branch D U P Site
(reached_trans _ _ _ _ _ _ Handler AtG) Body Low Men AtB Arms _).
intros w s Rw RunW;exact(warmed_sender w s ev (path_mapped _ _ _ _ Men Rw)
(proj2(Reads en w AtG Rw))RunW). }
assert(Inputs:inputs92 d e ev rec).
{
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men (proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true (path_mapped _ _ _ _ Men Hit)
(Nonce en t gc_col AtG Hit (or_introl eq_refl))(G en AtG t Hit)). }
intros w Rw.
pose proof(reached_trans _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row & Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(creation_alive_seed w ev Mw Seed)|]].
exact(creation_deploy_seed input ctxt s0 k lower a u w ev D U P Site
(reached_trans _ _ _ _ _ _ RG Rw) Body Low Mw Seed).
- intros h AtH;destruct(T h AtH)as(Inc & Seeds);split.
{ destruct(handler_nonce_origin d e h (proj1 Me)AtH)as(en & AtG & Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH)
(Nonce en h gc_rest2 AtG Hit (or_intror eq_refl))Inc). }
intros w last ex ActiveTail R Iw Fault.
exact(indexed_start_throw input ctxt s0 k lower a u w last e ev rec ex
D U P Site (reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ AtH R))
Body Low Fr Gap (Seeds w last ex ActiveTail R Fault) Iw Fault). }
split.
2:{ split;[|exact(proj2(Both d e Op Handler Ea))].
split;[exact Inputs|split].
- intros h AtH;exact(proj2(T h AtH)).
- exact(creation_setup_pointer input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
split.
- split;[exact Prefix|exact(generic_inputs_of_92 input ctxt s0 k lower a u e ev rec d D U P Site Body Low Fr Gap Handler Inputs)].
- intros h AtH;split;[exact(proj1(proj2 Inputs h AtH))|].
intros w Sc.
refine(proj2(creation_room_of_inputs input ctxt s0 k lower a u e ev rec d
D U P Site Body Low Fr Gap Handler Inputs _ h w AtH Sc)).
intros en R.
destruct(generic_entry_prefix d e en (proj1 Me) R)as(pre & RunP & Eq).
pose proof(Prefix e None pre (reached_root _ _) I RunP Logic.I)as Ip.
split.
+ exact(qbb_frame e pre en ev rec Eq (conj(proj1 Ip)(proj1(proj2 Ip)))).
+ exact(handler_room_creation input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first x e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) en R).
Qed.

Theorem publish_creation_handlers input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
bb_aw_head start lower ->all_creation103 start lower ->
creation_tail_publications start lower ->creation_publications start lower.
Proof.
intros D start U P AWH Src Res.
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(M:mapped start)by exact(conj(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)(Qz22.declaration_domain guestAst(set_structs ctxt(sourceInitialState input))s0 D)).
pose proof(Res head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain Ex Nest Pb)as Use.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Eop:w2n op=240 \/w2n op=245)by(cbn[List.In]in I;intuition congruence).
clear I;assert(NCp:~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)))by(intros[K V];exact(Skip(conj(or_intror K)V))).
pose proof(creation_handler_facts input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop Arena ev rec Ex Fr Gap Pb)as Ready.
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Start:forall d,w2n op=(if d:bool then 245 else 240) ->
forall z,reached_creation a z ev rec (if d then 245 else 240) ->u=set_locals(locals a)z ->
returned_start a u ev rec).
{ intros d Op z (e & value & t & h & last & Handler & Ea & Hrun & Ez & AtH & Ih & Rlast & Et) Exit.
assert(Decl:function_body(opcode_decl(if d then 245 else 240))=creation_handler d)by(destruct d;reflexivity).
rewrite Decl in Handler,AtH.
pose proof(reached_trans _ _ _ _ _ _ Handler AtH)as Reach.
pose proof(proj2(proj1(Ready d e Op Handler (reached_trans _ _ _ _ _ _ Site Handler) Ea)) h AtH)as(SeedN & Fits).
destruct(tail_return_light input ctxt s0 k lower a u h last a ev rec _ D U P Site Reach Body Low Fr Gap SeedN Ih Rlast)as(w & mid & Sc & Iw & Call & Last).
pose proof(proj2(proj2(Ready d e Op Handler (reached_trans _ _ _ _ _ _ Site Handler) Ea))h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index & b & Rb & Fb).
assert(Row:forall anchor,receipt_contract_site a u anchor ->launch_for w anchor).
{ intros anchor Seed.
assert(Final:state_frame u=state_frame last)by(rewrite Exit;change(state_frame z=state_frame last);now rewrite Ez).
pose proof(Seed d e h ev rec w last Handler Ea AtH Ih Sc Rlast Final)as Contract.
exact(normal_contract_for anchor input ctxt s0 k lower a u h w last ev rec _
D U P Site Reach Body Low Contract (proj1(proj1 Ih)) Sc Rlast). }
exists w,mid;split;[intros anchor No;discriminate No|];split;[intro Bad;discriminate Bad|];refine(conj (reached_trans _ _ _ _ _ _ Reach Sc)(conj Iw(conj (Fits w Sc)(conj Index(conj Row(conj _(conj Call _))))))).
{ exists b;exact(conj(reached_trans _ _ _ _ _ _ Reach Rb)Fb). }
rewrite Exit;change(state_frame z=state_frame mid);now rewrite Ez,Et. }
destruct Eop as[E|E].
- assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 240)))by(rewrite Fetch,<-E;reflexivity).
destruct(reached_pair_240 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>proj1(proj1(Ready false e E Rl Re Fe))) Body)as[Ok|(z & Hit & Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start false E z Hit Exit))].
- assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w 245)))by(rewrite Fetch,<-E;reflexivity).
destruct(reached_pair_245 start a u ev rec(proj1 M)Site Fa Ma Fr Gap Ex Pb Arena
(fun e Rl Re Fe=>proj1(proj1(Ready true e E Rl Re Fe))) Body)as[Ok|(z & Hit & Exit)];[left;exact Ok|right;rewrite E in Use;exact(Use z Hit Exit(Start true E z Hit Exit))].
Qed.
End Qz2fd0.

Module Qz2fd1.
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
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import Qz235d Qz11a8 Qzdb Qz1 Qz1cae Qz1bf Qze5 Qz1c39 Qz45b Qz1ca6 Qz45f Qz1f28 Qz1f24 Qz17 Qz90 Qz2ff Qz60f Qz7e Qz50 Qz2fcf Qz2fca Qz2e58 Qz5 Qz1d Qz1b14 Qz2f3f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Theorem creation_op_parent input ctxt s0 k lower (a u e t:S) d ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_pointer_context d e ev rec ->
evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
pointer_bank e e ev rec t \/
((exists v,r=Some(panSem.Return v)) /\normal_creation_call d e t ev rec (Some(panSem.Return(ValWord(n2w 1))))).
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Ctx Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(creation_run e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
{ left;destruct(proj2(proj2 Ctx)t _ Early eq_refl)as((B & Pl & _) & Ptr);exact(conj(conj B Pl)Ptr). }
set(en:=set_locals ls(dec_clock caller))in *.
pose proof(fun result=>creation_run_parent input ctxt s0 k lower a u e en mid d ev rec result D U P Site Handler At Body Low Me Fe Gap Ctx)as Step.
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
- destruct(Step _ Throw eq_refl)as[(B & Ptr)|(Bad & _)];[|discriminate Bad].
left;split;[exact(qbb_frame e mid t ev rec Back B)|].
unfold gas_cell;rewrite(f_equal memory Back:memory t=memory mid);exact Ptr.
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:state_frame post=state_frame mid)by exact(Qz1cae.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B & Ptr)|(Eq & h & z & v & last & Visit & Hbank & Zframe & Rest & Reach & W & Test & Exit)].
+ left;pose proof(qbb_frame e mid post ev rec F B)as(Bp & Pp).
assert(Mp:mapped post)by exact(mapped_preserved _ _ _ _ Call (path_mapped _ _ _ _ Me At)).
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
split.
* apply(qbb_frame e w t ev rec Back).
split;[exact(light_checked_stack_keep post w e ev rec _ 1 _ started_tail_checked Mp Fe Gap Bp Tail Go)|].
exact(proj2(buffered_phrase _ post w ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)Tail Go)).
* destruct(target_slot post ev rec Fe Gap(proj1 Bp))as(Cls & _ & Words & Apart & _).
unfold gas_cell;rewrite(f_equal memory Back:memory t=memory w).
rewrite(stack_phrase_kept _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact Ptr.
+ injection Eq as E;subst val.
assert(Hs:has_word post(strlit "started")(n2w 1))
by(unfold has_word,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return post w _ Hs Tail)as(ret & ->).
right;split;[exists ret;reflexivity|].
split;[reflexivity|];exists h,z,v,last.
assert(Final:state_frame t=state_frame mid).
{ rewrite Back,(Qz1c39.started_skip post w ret Hs Tail);exact F. }
exact(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach(conj W(conj Test(eq_trans Final Exit)))))))).
Qed.
End Qz2fd1.

Module Qz2fd2.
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
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import Qzdb Qz3 Qz1 Qz1caf Qz2df Qz13ce Qz1bf Qze5 Qz473 Qz22 Qz17 Qz90 Qz2ff Qz60f Qz10 Qz7e Qz50 Qz51 Qz2fd1 Qz2fcf Qz2e58 Qz1919 Qz5 Qz1d Qzc Qzed0 Qz2f3f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Lemma creation_dispatch_pointer input ctxt s0 k lower (a u:S) op ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=240 \/op=245) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
(forall (d:bool) h,op=(if d then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)h ->
state_frame h=state_frame a ->creation_pointer_context d h ev rec /\
(normal_creation_call d h u ev rec (Some(panSem.Return(ValWord(n2w 1)))) ->gas_cell u ev 112=gas_cell h ev 112)) ->
gas_cell u ev 112=gas_cell a ev 112.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:function_body(opcode_decl op)=creation_handler d)by(rewrite Kind;destruct d;reflexivity).
pose proof(reached_dispatch_entry frame_dispatch_call a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry a(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(dispatch_entry a(n2w op))=guest_table)by exact(proj1 M).
destruct(target_slot a ev rec Fe Gap Sx)as(_ & Hand & _).
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a u (n2w op) kk(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & hnd & Run & Handler & H & _)]).
- destruct(create_handler_return _ a _ z op rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(Ctx & Normal).
assert(Back:state_frame(set_locals(locals a)z)=state_frame t')by exact HEnd.
assert(Slot:gas_cell h ev 112=gas_cell a ev 112)by(unfold gas_cell;now rewrite(f_equal (@memory 64 _)En:memory h=memory a)).
rewrite <-Slot.
destruct(creation_op_parent input ctxt s0 k lower a _ h t' d ev rec _ D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH) Fe Gap Ctx HRun Logic.I)as[(_ & Eq)|(_ & Live)].
+ unfold gas_cell;rewrite(f_equal (@memory 64 _)Back:memory(set_locals(locals a)z)=memory t');exact Eq.
+ apply Normal.
destruct Live as(Ret & b & y & w & last & At & Bh & Ez & Hit & Bw & Start & Test & End).
split;[exact Ret|];exists b,y,w,last.
exact(conj At(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(create_handler_exception _ a _ z op exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
rewrite Decl in AtH,HRun.
destruct(creation_op_parent input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH) Fe Gap (proj1(Ready d h Kind AtH En)) HRun eq_refl)
as[(((St & _) & _) & Keep)|((v & Bad) & _)];[|discriminate Bad].
assert(Slot:gas_cell z ev 112=gas_cell a ev 112).
{ unfold gas_cell in Keep|-*;rewrite(f_equal (@memory 64 _)HEnd:memory z=memory t'),Keep,(f_equal (@memory 64 _)En:memory h=memory a);reflexivity. }
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals HostMemory.HostMemory)HEnd).
pose proof(executing_stack_data t' z ev rec MGz St)as Sz.
pose proof(mapped_preserved _ (dispatch_entry a(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Words).
unfold gas_cell;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End Qz2fd2.

Module Qz2fd3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23f9 Qz198 Qz3 Qz1 Qz7f Qz25b Qzf5b Qz7e Qz50 Qz51 Qz5 Qz49 Qzef0.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma normal_to_open (s t:S) ret parent prev msg:
start_bindings s parent prev msg (n2w 2) ->
evaluate(function_body guestFn_start_child,s)=(Some(panSem.Return ret),t) ->
exists en last z,reached(function_body guestFn_start_child)s open_target en /\
start_bindings en parent prev msg (n2w 2) /\evaluate(open_target,en)=(Some(panSem.Return ret),last) /\
state_frame t=state_frame last /\
reached(function_body guestFn_start_child)s child_prelude (ordinary_entry s) /\
evaluate(child_prelude,ordinary_entry s)=(None,z) /\en=z /\creation_locals s en.
Proof.
intros Bind Run;destruct(returned_decl _ _ _ _ _ _ _ Run) as (v & z & [= <-] & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(u:=st) in Body end.
assert(B:start_bindings u parent prev msg (n2w 2)).
{ destruct Bind as(C & Ev & Rec & Msg & Kind);unfold start_bindings,u,has_word;cbn [set_var set_locals code globals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct start_setup_checked as(A & N).
destruct(advance_start_setup _ _ _ _ _ _ _ _ _ A B Body) as (u1 & Step1 & B1 & T1).
destruct(after_raise_guard _ _ _ _ _ _ _ T1) as (Guard & T2).
destruct(advance_start_setup _ _ _ _ _ _ _ _ _ N B1 T2) as (en & Step3 & B3 & T3).
exists en,z,u1;split.
2:{ refine(conj B3(conj T3(conj eq_refl(conj _(conj Step1 _))))).
- eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run].
- change(evaluate(panLang.Skip,u1)=(None,en))in Step3;rewrite evaluate_eqn in Step3;injection Step3 as <-.
split;[reflexivity|].
change(evaluate(child_prelude,set_var(strlit "csnap")(ValWord(n2w 0))s)=(None,u1))in Step1.
apply creation_init_locals;[exact(proj2(proj2(proj2(proj2 Bind))))|].
rewrite evaluate_eqn in Step1;cbn [child_prelude function_body guestFn_start_child body evaluate_body eval set_var set_locals locals] in Step1.
rewrite FLOOKUP_UPDATE,(proj2(proj2(proj2(proj2 Bind)))) in Step1;exact Step1. }
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Step1)]|apply(seq_right_run _ _ u1 u1);rewrite evaluate_eqn;cbn [evaluate_body];rewrite Guard;change(evaluate(panLang.Skip,u1)=(None,u1));rewrite evaluate_eqn;reflexivity]|exact(seq_right_run _ _ _ _ Step3)].
Qed.
End Qz2fd3.

Module Qz2fd4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz240a Qz198 Qz2b9 Qz3 Qz1 Qz2ef3 Qz2ef5 Qz1f27 Qz13ce Qz2fd3 Qz25b Qz353 Qzf5b Qz7e Qz50 Qz51 Qz684 Qz1a3 Qz5 Qzef0.
Import Qz2f66 Qz242d Qz22b1 Qz1a59.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma normal_sc_open (s t:S) ev rec:
code s=guest_table ->launch_index s ->executing_stack_state s ev rec ->evaluate(sc_call,s)=(None,t) ->
exists msg en z caller last rv,(forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals s)key) /\
launch_index en /\has_word en(strlit "kind")(n2w 2) /\
(forall key,key=strlit "cm" \/List.In key resume_args ->FLOOKUP(locals caller)key=FLOOKUP(locals en)key) /\
reached sc_call s child_prelude en /\state_frame en=state_frame s /\
evaluate(child_prelude,en)=(None,z) /\caller=z /\
reached sc_call s open_target caller /\start_bindings caller ev rec msg(n2w 2) /\
evaluate(open_target,caller)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\scalar_locals caller(strlit "csnap"::resume_args).
Proof.
intros C (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & m & ca & sender & sp & fp & T & J & Floor & Cm & Cell & K & From & Read & Ms & Fs & Room & Sp & Fp) ((Ev & Rec & _) & _) Run.
destruct(returning_local_call s t None _ _ Run)as(p & ls & rt & rv & fin & Entry & Body & Exit & _).
assert(At:reached sc_call s p(set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
destruct Entry as(vs & A & L & _).
pose proof(start_scalar_inputs s vs p ls rt C L)as Sc.
change(extra.OPT_MMAP(eval s)Qz240a.create_args=Some vs)in A.
cbn[Qz240a.create_args extra.OPT_MMAP eval]in A;rewrite Cm,Ms,Fs in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals s)(strlit "contract_address"))in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP guest_table(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(function_body guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- Hls _|discriminate L].
subst ls.
lazymatch type of Body with evaluate(_,?x)=_=>set(entry:=x)in * end.
assert(Bind:start_bindings entry ev rec m(n2w 2)).
{ exact(conj C(conj Ev(conj Rec(conj eq_refl eq_refl)))). }
destruct(normal_to_open entry fin rv ev rec m Bind Body)as(caller & last & z & Hit & B & RunO & End & Pre & RunP & Data & Snap & Names).
assert(Keys:scalar_locals caller(strlit "csnap"::resume_args)).
{ intros key [<-|In];[exact Snap|].
destruct(Sc key In)as(w & H);exists w;unfold has_word;rewrite Names by auto;exact H. }
exists m,(ordinary_entry entry),z,caller,last,rv.
split.
{ intros key [-> | ->];rewrite Names by(right;right;cbn;tauto);[symmetry;exact Ms|symmetry;exact Fs]. }
split.
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca,sender,sp,fp.
destruct(prelude_frame_tables s (ordinary_entry entry) bs pl rows n bo arr tx log builder msg fence first ca eq_refl T K)as(Ts & Ks).
refine(conj Ts(conj J(conj Floor(conj eq_refl(conj Cell(conj Ks(conj From _))))))).
refine(conj _(conj eq_refl(conj eq_refl(conj Room(conj Sp Fp))))).
destruct Read as[Sep|R];[now left|right].
exact(created_key_keep s (ordinary_entry entry) _ _ _ _ _ _ (preserve_reservations_frame s (ordinary_entry entry) bs tx msg fence first eq_refl)R). }
split;[reflexivity|split].
{ intros key In;rewrite Names by tauto.
destruct In as[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity. }
exact(conj(reached_trans _ _ _ _ _ _ At Pre)(conj eq_refl(conj RunP(conj Data
(conj(reached_trans _ _ _ _ _ _ At Hit)(conj B(conj RunO(conj(eq_trans Exit End)Keys)))))))).
Qed.
End Qz2fd4.

Module Qz2fd5.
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
Import Qz22b1 Qz1a59 Qzdb Qz1 Qz2ef3 Qz2f66 Qz50 Qz2f86 Qz2f87 Qz5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

(* At the transition into start_child the local arguments are rebound,
   but the scratch cursor still identifies the same message. *)
Lemma rebind_launch_for (s en:S) anchor:
state_frame en=state_frame s ->launch_index en ->launch_for s anchor ->launch_for en anchor.
Proof.
intros Frame (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & m & _ & _ & sp & fp &
_ & _ & _ & Cm & _ & _ & _ & _ & Ms & Fs & Room & Sp & Fp)
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & cm & ca & sender & _ & _ &
T & J & Floor & _ & Addr & New & Sent & Read & _ & _ & _ & Ptr & _).
pose proof(f_equal globals Frame:globals en=globals s)as G.
pose proof(f_equal memory Frame:memory en=memory s)as W.
rewrite <-G,Sp in Ptr;injection Ptr as <-.
destruct(prelude_frame_tables s en bs pl rows n bo arr tx log builder anchor fence first ca Frame T New)as(Te & Ke).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Te(conj _(conj Floor(conj Cm(conj _(conj Ke(conj _(conj _(conj Ms(conj Fs(conj Room(conj Sp Fp)))))))))))).
- now rewrite G.
- unfold gas_cell;rewrite W;exact Addr.
- unfold gas_cell;rewrite W;exact Sent.
- destruct Read as[Sep|R];[now left|right].
exact(created_key_keep s en _ _ _ _ _ _ (preserve_reservations_frame s en bs tx anchor fence first Frame)R).
Qed.
End Qz2fd5.

Module Qz2fd6.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz241e Qz241a Qz2b9 Qz3 Qz1 Qz2ef3 Qz2fd0 Qz1bf Qze5 Qz22 Qz1f25 Qz1f28 Qz17 Qz2fd4 Qz2ff Qz60f Qzf5b Qz7e Qz50 Qz1a3 Qz5 Qz1d Qzef0 Qz5f.
Import Qz23ef Qz1f27 Qz2f66.
Import Qz96b.
Import Qz2f87 Qz2f88 Qz2fd5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_origin (a caller:S) :=
exists b w,reached frame_dispatch_call a (nonce_tail false)b /\reached frame_dispatch_call a sc_call w /\
FLOOKUP(globals b)(strlit "frame_mem_ptr")=FLOOKUP(globals w)(strlit "frame_mem_ptr") /\
FLOOKUP(globals w)(strlit "frame_mem_ptr")=FLOOKUP(locals w)(strlit "child_mem_mark") /\
(forall key,key=strlit "child_mark" \/key=strlit "child_mem_mark" ->FLOOKUP(locals caller)key=FLOOKUP(locals w)key).

Import Qzdb.
Definition returned_creation_open_at (track:bool) (watch:option(word 64)) (a u:S) ev rec :=
exists msg caller last rv,watched_launch watch a caller /\(track=true ->gas_cell caller ev 112=gas_cell a ev 112) /\
reached frame_dispatch_call a open_target caller /\start_bindings caller ev rec msg(n2w 2) /\
creation_origin a caller /\(forall anchor,receipt_contract_site a u anchor ->launch_for caller anchor) /\
launch_index caller /\guest_arenas caller /\qbb a ev rec caller /\parent_push_fits caller ev /\
evaluate(open_target,caller)=(Some(panSem.Return rv),last) /\state_frame u=state_frame last /\
exists entry opened frame ready,reached frame_dispatch_call a(function_body guestFn_frame_open)entry /\
has_word entry(strlit "msg")msg /\has_word entry(strlit "kind")(n2w 2) /\state_frame entry=state_frame caller /\
evaluate(function_body guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\
reached frame_dispatch_call a after_open ready /\state_frame ready=state_frame opened /\
scalar_locals ready(strlit "csnap"::resume_args) /\locals ready=locals caller /\
evaluate(after_open,ready)=(Some(panSem.Return rv),last).

Definition returned_creation_open := returned_creation_open_at false None.

Theorem returned_open_at track watch input ctxt s0 k lower (a u:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->returned_start_at track watch a u ev rec ->returned_creation_open_at track watch a u ev rec.
Proof.
intros D start U P Root DRun Cut Fe Gap (w & mid & Tracked & Slot & Rd & Iw & Fits & Index & Tagged & (b & Rb & Fb) & Call & End).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(normal_sc_open w mid ev rec(proj1 Mw)Index(proj1(proj1 Iw))Call)
as(msg & en & z & caller & last & rv & Same & Seed & Kind0 & Names & R & Frame & Pre & Data & At & Bind & RunO & Exit & Keys).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
subst z.
assert(Fit:parent_push_fits en ev)by(change(parent_push_fits(state_frame en)ev);rewrite Frame;exact Fits).
destruct(proj1(launch_forget en) Seed)as(orig & Initial).
pose proof(launch_prelude_for orig input ctxt s0 k lower a u en caller a ev rec D U P Root
(reached_trans _ _ _ _ _ _ Rd R) DRun Cut Fe Gap (path_mapped _ _ _ _ Mw R)
Visit Initial Kind0 Names (qbb_frame a w en ev rec Frame Iw) Pre Fit)as(ForOrig & Room & _).
pose proof(proj2(launch_forget caller)(ex_intro _ orig ForOrig))as Launch.
assert(Base:prelude_indexed en).
{ destruct Seed as(bs & pl & rows & n & bo & arr & tx & log & builder & m & fence & first & cm & ca & sender & sp & fp & T & J & Floor & Cm & Cell & K & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,m,fence,first,cm,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind0(conj Cell K)))))). }
pose proof(indexed_prelude_parent input ctxt s0 k lower a u en caller a ev rec D U P Root
(reached_trans _ _ _ _ _ _ Rd R) DRun Cut Fe Gap (path_mapped _ _ _ _ Mw R)
Base (qbb_frame a w en ev rec Frame Iw) Pre)as(Iz & Keep).
assert(Time:lower<=clock(snd(evaluate(frame_dispatch_call,a))))by(now rewrite DRun).
assert(Origin:creation_origin a caller).
{ exists b,w;refine(conj Rb(conj Rd(conj Fb(conj _ Same)))).
destruct Index as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & fp &
_ & _ & _ & _ & _ & _ & _ & _ & _ & Fp & _ & _ & FpG).
rewrite FpG,Fp;reflexivity. }
assert(AtCaller:forall anchor,receipt_contract_site a u anchor ->launch_for caller anchor).
{ intros anchor H.
pose proof(rebind_launch_for w en anchor Frame Seed (Tagged anchor H))as StartRows.
exact(proj1(launch_prelude_for anchor input ctxt s0 k lower a u en caller a ev rec D U P Root
(reached_trans _ _ _ _ _ _ Rd R) DRun Cut Fe Gap (path_mapped _ _ _ _ Mw R)
Visit StartRows Kind0 Names (qbb_frame a w en ev rec Frame Iw) Pre Fit)). }
exists msg,caller,last,rv;split.
{ intros anchor Pick.
destruct(Tracked anchor Pick)as(Row & Saved).
pose proof(rebind_launch_for w en anchor Frame Seed Row)as StartRows.
destruct(launch_prelude_for anchor input ctxt s0 k lower a u en caller a ev rec D U P Root
(reached_trans _ _ _ _ _ _ Rd R) DRun Cut Fe Gap (path_mapped _ _ _ _ Mw R)
Visit StartRows Kind0 Names (qbb_frame a w en ev rec Frame Iw) Pre Fit)as(Final & _ & WordKeep).
split;[exact Final|rewrite WordKeep;unfold gas_cell;rewrite(f_equal memory Frame:memory en=memory w);exact Saved]. }
split.
{ intro Yes;rewrite Keep;change(gas_cell(state_frame en)ev 112=gas_cell a ev 112);rewrite Frame;exact(Slot Yes). }
refine(conj Visit(conj Bind(conj Origin(conj AtCaller(conj Launch(conj(creation_open_arenas input ctxt s0 k lower _ a caller D U P Root Visit Time)
(conj Iz(conj Room(conj RunO(conj(eq_trans End Exit)_)))))))))).
destruct Bind as(C & _ & _ & Cm & Kind).
destruct(creation_open_call _ _ _ _ _ _ C Cm Kind Visit RunO)
as(entry & opened & frame & ready & Ro & Msg & K & F & E & Rr & Fr & L & Rest).
exists entry,opened,frame,ready.
refine(conj Ro(conj Msg(conj K(conj F(conj E(conj Rr(conj Fr(conj _(conj L Rest))))))))).
unfold scalar_locals,has_word;rewrite L;exact Keys.
Qed.

Definition returned_open := returned_open_at false None.
End Qz2fd6.

Module Qz2fd7.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz27a6 Qzdb Qz2b9 Qz3 Qz2a5 Qz1 Qz150 Qz1bf Qze5 Qz1f25 Qz17 Qz2ff Qzf5b Qz7e Qz50 Qz51 Qzeed Qz2fd6 Qz5 Qz1d6a Qzef0 Qz5f.
Import Qz2f66.
Import Qz96b.
Import Qz2f87 Qz2f88.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qzdb.
Import Qz2fd0.
Definition resumed_creation_at (track:bool) (watch:option(word 64)) (a u:S) ev rec :=
exists msg caller last rv,watched_launch watch a caller /\(track=true ->gas_cell caller ev 112=gas_cell a ev 112) /\
reached frame_dispatch_call a open_target caller /\start_bindings caller ev rec msg(n2w 2) /\
creation_origin a caller /\(forall anchor,receipt_contract_site a u anchor ->launch_for caller anchor) /\
launch_index caller /\guest_arenas caller /\qbb a ev rec caller /\parent_push_fits caller ev /\
evaluate(open_target,caller)=(Some(panSem.Return rv),last) /\state_frame u=state_frame last /\
exists entry opened frame ready,reached frame_dispatch_call a(function_body guestFn_frame_open)entry /\
has_word entry(strlit "msg")msg /\has_word entry(strlit "kind")(n2w 2) /\state_frame entry=state_frame caller /\
evaluate(function_body guestFn_frame_open,entry)=(Some(panSem.Return frame),opened) /\
reached frame_dispatch_call a after_open ready /\state_frame ready=state_frame opened /\
scalar_locals ready(strlit "csnap"::resume_args) /\locals ready=locals caller /\
evaluate(after_open,ready)=(Some(panSem.Return rv),last) /\
exists sp child cr mark mark2 entry0 final out,
FLOOKUP(globals caller)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n rec /\
frame=ValWord child /\frame_record child /\w2n child+280<=w2n sp /\
FLOOKUP(globals opened)(strlit "cur_cont")=Some(ValWord cr) /\
has_word ready(strlit "child_mark")mark /\has_word ready(strlit "child_mem_mark")mark2 /\
reached frame_dispatch_call a(function_body guestFn_frame_start)entry0 /\mapped entry0 /\
globals entry0=globals opened /\(forall addr,~resume_record_cells cr addr ->memory entry0 addr=memory opened addr) /\
frame_link entry0 cr ev rec (n2w 2) msg /\
gas_cell entry0 cr 48=panSem.Word mark /\gas_cell entry0 cr 56=panSem.Word mark2 /\
evaluate(function_body guestFn_frame_start,entry0)=(Some(panSem.Return out),final) /\
memory_globals u=memory_globals final.

Theorem resume_creation_at track watch (a u:S) ev rec:
mapped a ->frame_record ev ->w2n rec+104<=w2n ev ->returned_creation_open_at track watch a u ev rec ->resumed_creation_at track watch a u ev rec.
Proof.
intros Ma Fe Gap (msg & caller & last & rv & Tracked & Slot & Visit & Bind & Origin & Tagged & Launch & Arena & Q & Room & Run & Exit &
en & opened & frame & ready & Ro & M & K & F & Open & After & AF & Scalars & L & Resumed).
exists msg,caller,last,rv;split;[exact Tracked|];split;[exact Slot|];refine(conj Visit(conj Bind(conj Origin(conj Tagged(conj Launch(conj Arena(conj Q(conj Room(conj Run(conj Exit _)))))))))).
exists en,opened,frame,ready;refine(conj Ro(conj M(conj K(conj F(conj Open(conj After(conj AF(conj Scalars(conj L(conj Resumed _)))))))))).
destruct Bind as(C & Ev & Prev & _).
destruct Arena as(hp & fp & sp & (_ & Fe0 & Se0) & _ & _ & Floor & Low & _).
destruct(executing_scratch_ptr caller ev rec(proj1(proj1 Q)))as(top & H & _ & Le).
rewrite Se0 in H;injection H as <-.
pose proof(f_equal globals F:globals en=globals caller)as G.
rewrite <-G in Ev,Prev,Fe0,Se0.
pose proof(path_mapped _ _ _ _ Ma Ro)as Me.
destruct(frame_open_separation en opened ev fp sp frame (proj1 Me) Ev Fe0 Se0 Floor Low ltac:(lia) Fe Open)as(child & -> & Fr & End & _).
destruct(frame_open_saved_link en opened ev rec(n2w 2)msg _ (proj1 Me) Ev Prev K M Open)
as(c & cr & [= <-] & _ & Cur & OldLink).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Lready:frame_link ready cr ev rec (n2w 2)msg)by(change(frame_link(state_frame ready)cr ev rec(n2w 2)msg);rewrite AF;exact OldLink).
destruct(Scalars(strlit "child_mark")ltac:(cbn;tauto))as(mark & W1).
destruct(Scalars(strlit "child_mem_mark")ltac:(cbn;tauto))as(mark2 & W2).
destruct(resume_credit frame_dispatch_call a ready last cr ev rec (n2w 2) msg mark mark2 rv
After (path_mapped _ _ _ _ Ma After) CurR Lready W1 W2 Scalars Resumed)
as(entry & final & out & LocalStart & Men & Ge & Keep & Link & A & B & Body & Fin).
exists sp,child,cr,mark,mark2,entry,final,out.
rewrite G in Se0.
refine(conj Se0(conj Le(conj eq_refl(conj Fr(conj End(conj Cur(conj W1(conj W2(conj LocalStart(conj Men _)))))))))).
refine(conj _(conj _(conj Link(conj A(conj B(conj Body _)))))).
- rewrite Ge;exact(f_equal globals AF).
- intros addr Away;rewrite Keep by assumption;rewrite(f_equal memory AF:memory ready=memory opened);reflexivity.
- change(memory_globals(state_frame u)=memory_globals final);rewrite Exit;exact Fin.
Qed.

Definition resume_creation := resume_creation_at false None.
End Qz2fd7.

Module Qz2fd8.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qz2f85.
Import Qz22b1 Qz243d Qz242d Qz2222 Qzdb Qz1 Qz1176 Qz2f66 Qz5 Qzde9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_transfer_rows (s en:S) msg hp:
table_heap_frame s en hp hp ->
FLOOKUP(globals en)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
(forall off,off<=168 ->gas_cell en msg off=gas_cell s msg off) ->
has_word s(strlit "cm")msg ->launch_index s ->
readable_nested_transfer_rows en msg /\exists key,transfer_seed en msg key.
Proof.
intros Frame J Cells Cm (bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first & m & recipient & sender & sp & fp &
(R & Ix & Fld & Links) & Log & Mark & Name & Recv & B & Send & A & _).
unfold has_word in Cm,Name;rewrite Cm in Name;injection Name as <-.
pose proof(indexed_table_heap_frame s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
assert(Lift:forall key,readable_key bs tx anchor fence first s key ->readable_key bs tx anchor fence first en key).
{ intros key [K|K];[now left|right].
refine(created_key_keep s en _ _ _ _ _ _ _ K).
intros X Y;exact(proj1(relocation_heap s en bs tx anchor fence first hp hp Frame X Y)). }
split.
2:{ exists recipient;split;[rewrite Cells by lia;exact Recv|].
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender.
split;[exact Tables|split;[now rewrite J|split;[exact Mark|split;[rewrite Cells by lia;exact Send|split;[exact(Lift sender A)|]]]]].
refine(created_key_keep s en _ _ _ _ _ _ _ B).
intros X Y;exact(proj1(relocation_heap s en bs tx anchor fence first hp hp Frame X Y)). }
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split;[exact Tables|].
rewrite J,Cells,Cells by lia;exact(conj Log(conj Send(conj Recv(conj (Lift sender A) (Lift recipient (or_intror B)))))).
Qed.
End Qz2fd8.

Module Qz2fd9.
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
Import alignment.
Import SourceSemantics Parameters.
Import ListNotations.
Import Qz2978 Qz2967 Qz23ef Qz2972 Qzdb Qz1 Qz1f27 Qz1bf Qz46 Qze5 Qzd8a Qz113c Qzf5b Qz7e Qz9ff Qz50 Qz843 Qz2fd6 Qz1a3 Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_capture (start d t s last:S) ev (rec:word 64) child cr sp fp rv lower:
reached Qz1d.entry_call start frame_dispatch_call d ->
evaluate(frame_dispatch_call,d)=(None,t) ->lower<=clock t ->
reached frame_dispatch_call d open_target s ->
evaluate(open_target,s)=(Some(panSem.Return rv),last) ->state_frame t=state_frame last ->
creation_origin d s ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer s ev ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
has_word s(strlit "child_mark")sp ->has_word s(strlit "child_mem_mark")fp ->
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) ->
gas_cell t cr 48=panSem.Word sp ->gas_cell t cr 56=panSem.Word fp ->
(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
ready_operand_bank t child cr ->capture_on_switch start d t ev lower.
Proof.
intros Root Run Time Visit Call Exit (b & w & Rb & Rw & Fbw & W & Names) Fr Gap
(p & Ptr & Base & Len & Fit) Fp Sm Fm Cur S48 S56 Upper Ready _ r Cr.
rewrite Cur in Cr;injection Cr as <-.
unfold has_word in Sm,Fm.
rewrite Names in Sm,Fm by auto.
rewrite Fm in W;rewrite W in Fbw;rewrite Fp in Ptr;injection Ptr as <-.
assert(Cut:forall q y,reached frame_dispatch_call d q y ->clock t<=clock y).
{ intros q y Hit;pose proof(reached_return_time _ _ _ _ Hit)as L;rewrite Run in L.
destruct(evaluate(q,y))as[o v]eqn:E;exact(N.le_trans _ _ _ L(evaluate_clock _ _ _ _ E)). }
split.
- exists (nonce_tail false),b,open_target,s,last,rv.
pose proof(reached_return_time _ _ _ _ Visit)as TL;rewrite Run,Call in TL.
refine(conj (or_intror eq_refl)(conj Rb(conj (N.le_trans _ _ _ Time(Cut _ _ Rb))
(conj(or_intror eq_refl)(conj Visit(conj Call(conj (N.le_trans _ _ _ Time TL)(conj(f_equal globals Exit:globals t=globals last) _)))))))).
assert(Mark:load_table(memory t)cr 56=fp)by(change(theWord(gas_cell t cr 56)=fp);now rewrite S56).
rewrite Mark;split;[exact Fbw|split;[exact Fp|]].
assert(Fields:forall i,i<=40 ->load_table(memory t)ev i=load_table(memory s)ev i).
{ intros i Bound;unfold load_table;rewrite Upper;[reflexivity|].
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold saved_buffer;rewrite !Fields by lia;auto.
- split.
+ refine(record_at_exit_run start d t t cr _ _ _ (reached_root _ _) Run eq_refl _).
exists sp,fp;split;[exact S48|split;[exact S56|]].
exists sc_call,w,sc_args;refine(conj (reached_trans _ _ _ _ _ _ Root Rw)(conj _(conj (Cut _ _ Rw)(conj Sm Fm)))).
split;reflexivity.
+ intros c A;pose proof(proj1(proj1 Ready))as B;unfold active_child in A,B;rewrite B in A;now injection A as <-.
Qed.
End Qz2fd9.

Module Qz2fda.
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
Import alignment.
Import SourceSemantics Parameters.
Import ListNotations.
Import Qz239b Qz2997 Qz243e Qz243d Qzdb Qz3 Qz2f5 Qz2a5 Qz1 Qz2fd8 Qz13d2 Qz13cd Qzd91 Qz150 Qz1bf Qz46 Qz1140 Qz2b2 Qze5 Qz13af Qzdf8 Qzd8a Qz113c Qz22 Qz2f0 Qz1f25 Qz17 Qz946 Qzdc8 Qz2b4 Qz504 Qzef7 Qz2ff Qz60f Qzf5b Qz7e Qz1957 Qz2fd7 Qz4b7 Qzeba Qz1a3 Qz5 Qz1d Qz1197 Qz1c4b Qz162 Qz5f.
Import Qz22b1 Qz2fd9 Qz2972 Qz2978 Qz50 Qz51.
Import Qz96b Qz2f89 Qz2f85 Qz2f86 Qz2f87 Qz2f88 Qzde9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_publication_layout track watch input ctxt s0 k lower (d t:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached Qz1d.entry_call (set_clock k s0) frame_dispatch_call d ->
mapped d ->frame_record ev ->w2n rec+104<=w2n ev ->
unpaired_releases_from Qz1d.entry_call (set_clock k s0) lower ->
saved_pair_words Qz1d.entry_call (set_clock k s0) lower ->lower<=clock t ->
evaluate(frame_dispatch_call,d)=(None,t) ->resumed_creation_at track watch d t ev rec ->
(track=true ->gas_cell t ev 112=gas_cell d ev 112) /\
(forall anchor,watch=Some anchor ->gas_cell t anchor 32=gas_cell d anchor 32) /\
capture_on_switch (set_clock k s0) d t ev lower /\observed_equal d t ev rec /\
(exists caller,reached frame_dispatch_call d open_target caller /\qbb d ev rec caller /\parent_push_fits caller ev /\
(forall i,i<280 ->gas_cell t ev i=gas_cell caller ev i)) /\
creation_address d t /\exists child cr msg,active_child t child /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\
frame_record child /\w2n cr+104<=w2n child /\w2n child+280<=w2n rec /\
frame_link t cr ev rec (n2w 2) msg /\placed_frame_buffer t child.
Proof.
intros D Root Md Fr0 Gap0 U Pairs Time Run
(msg & s & last & rv & Tracked & Slot & Visit & (Cs & Ev & Old & Cm & _) & Origin & Tagged & Launch & Arena & Q & Fits & Call & Exit &
en & opened & frame & ready & Ro & M & K & F & Open & After & AF & Scalars & L & Resumed &
sp & child & cr & mark & mark2 & entry & final & out & Sp & Le & -> & Fr & End & Cur & W1 & W2 &
LocalStart & Men & Gentry & Keep & Link & Cell48 & Cell56 & Body & Final).
pose proof(path_mapped _ _ _ _ Md Visit)as Ms.
pose proof(path_mapped _ _ _ _ Md Ro)as Me.
pose proof Launch as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & m & _ & _ & top & _ &
_ & _ & _ & Name & _ & _ & _ & _ & _ & _ & Size & Sc & _).
unfold has_word in Name;rewrite Cm in Name;injection Name as <-.
rewrite Sp in Sc;injection Sc as ->.
destruct Arena as(hp & fp & st & (Hp & Fp & St) & Ord).
rewrite Sp in St;injection St as <-.
pose proof Ord as(_ & Limit & Floor & Low & _).
pose proof(f_equal globals F:globals en=globals s)as Gen.
assert(P:arena_pointers en hp fp msg)by(unfold arena_pointers;rewrite Gen;auto).
pose proof P as(_ & Fe & Se).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt top);lia).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite Gen).
assert(Cont:continuation_word en)by(exists rec;now rewrite Gen).
assert(Em:empty_word en).
{ destruct Q as((((_ & _ & Emp & _) & _) & _) & _);unfold empty_word;rewrite Gen;exact Emp. }
pose proof(returned_frame_open_length en opened ev msg fp msg _ (ValWord child) Me Ee M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) Open)as CodeRoom.
pose proof(open_preserves_arenas en opened _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open Post)
as(cc & cr0 & [= <-] & Act & Cur0 & Bottom & Gap & Placed & _).
rewrite Cur in Cur0;injection Cur0 as <-.
destruct(frame_open_disjoint_memory en opened ev(n2w 2)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom(load_cell_word en msg 40)(load_cell_word en msg 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Msg & _).
destruct(opening_heap_frame en opened ev (n2w 2) msg hp fp msg _ Me Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ee Cont K M Open)as(Ho & Heap & _).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[reflexivity|].
intros(off & Off & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite (Above a ltac:(lia)),(Preserve Em a A),(f_equal memory F:memory en=memory s);reflexivity. }
assert(Fields:forall i,i<176 ->gas_cell entry msg i=gas_cell s msg i).
{ intros i I;apply HighCell;rewrite frame_slot_offset by lia;lia. }
assert(Ev':active_child entry child)by(unfold active_child;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:gas_cell entry child 112=panSem.Word msg).
{ unfold gas_cell;rewrite Above;[exact Msg|rewrite frame_slot_offset by lia;lia]. }

assert(Registered:forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key).
{ intros key In.
pose proof(proj1(forallb_forall _ _)opening_registered key In)as Qr;apply andb_true_iff in Qr as[C H].
rewrite Gentry,(run_keeps_key key _ C (function_body guestFn_frame_open,en) (proj1 Me) H _ _ Open);exact(f_equal (fun g=>FLOOKUP g key) Gen). }
assert(TableFrame:table_heap_frame s entry hp hp).
{ constructor.
* exact Hp.
* unfold heap_ptr_at;rewrite Gentry;exact Ho.
* exact(proj1(proj2(proj2(proj2(proj2(proj2 Ord)))))).
* exact(conj(N.le_refl _)Limit).
* exact(Registered _ (or_intror(or_introl eq_refl))).
* exact(Registered _ (or_intror(or_intror(or_introl eq_refl)))).
* now rewrite(proj2 Men),(proj2 Ms).
* rewrite(reached_byte_order _ _ _ _ LocalStart),(reached_byte_order _ _ _ _ Visit);reflexivity.
* intros a Small;rewrite Keep,(Heap a ltac:(lia)),(f_equal memory F:memory en=memory s);[reflexivity|].
intros(i & I & ->);rewrite frame_slot_offset in Small by lia;lia. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals s)(strlit "journal")).
{ assert(Check:call_global_check (strlit "journal")(preserves_key (strlit "journal") 10)(function_body guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite Gentry,(full_globals_sound _ _ (preserves_key_sound _ 10) _ Check en opened _ (proj1 Me) Open),Gen;reflexivity. }
pose proof(creation_transfer_rows s entry msg hp TableFrame Journal (fun i I=>Fields i ltac:(lia)) Cm Launch)as Seeds.
destruct Seeds as(Rows & key & Seed).
assert(Paid:readable_start_mode entry child cr msg).
{ split;[exact Rows|]. split.
2:{ destruct(opened_child_handle_layout en opened ev(n2w 2)msg fp msg(ValWord child)Me Ee Cont K M Fe Se
ltac:(destruct Ord as(_ & _ & O3 & _);exact O3) Low ltac:(destruct Ord as(_ & _ & _ & _ & O5 & _);exact O5) Open)
as(c3 & r3 & R3 & _ & Cur3 & _ & _ & Fo).
injection R3 as <-;rewrite Cur in Cur3;injection Cur3 as <-.
apply(fresh_log_fields_memory_frame opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite frame_slot_offset in Later by lia;lia. }
destruct(frame_open_operand_stack en opened ev(n2w 2)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low
(or_intror(N.le_refl _))Room(load_cell_word en msg 120)CodeRoom Open)
as(ch & cr0 & base0 & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite Gentry;exists fp0,sp0;auto. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(readable_paid_start_links input ctxt s0 k lower entry final child cr msg out D U Pairs (N.le_trans _ _ _ Time Cl)
(reached_trans _ _ _ _ _ _ Root LocalStart) Ev' Cur' Fr Bottom Gap Ptr Paid Body)as(Ef & CurF & Watch & _ & Pointer).
assert(Upper:forall a,w2n rec<=w2n a ->memory t a=memory s a).
{ intros a H;rewrite(f_equal fst Final:memory t=memory final),Watch;[apply HighCell;lia|].
split;[right;lia|intro Bad;subst a;rewrite frame_slot_offset in H by lia;lia]. }
pose proof(proj1(proj2 Fr0))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall b i,w2n b<=w2n ev ->i<=280 ->w2n(b+n2w i)%w=w2n b+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split.
{ intro Yes;unfold gas_cell;rewrite Upper by(rewrite Off by lia;lia);exact(Slot Yes). }
assert(Posted:forall anchor,launch_for s anchor ->
(exists bs tx fence first,created_key t bs tx anchor fence first key) /\gas_cell t anchor 32=gas_cell s anchor 32).
{ intros anchor AtLaunch.
pose proof(launch_for_open s msg anchor Cm AtLaunch)as StartRows.
pose proof(receipt_open_rows s entry msg anchor hp TableFrame Journal (fun i I=>Fields i ltac:(lia)) StartRows)as RowsAtEntry.
pose proof(receipt_start_key input ctxt s0 k lower d t entry final child cr msg key out anchor
D U Pairs Root Run Time LocalStart Ev' Cur' Fr Bottom Gap Ptr
(proj1(proj2 Paid)) (proj2(proj2 Paid)) RowsAtEntry (proj1 Seed) Body Final)as(Key & WordKeep).
split;[exact Key|exact(eq_trans WordKeep(receipt_open_recipient s entry msg anchor hp TableFrame StartRows))]. }
split.
{ intros anchor Pick;destruct(Tracked anchor Pick)as(Row & Saved).
exact(eq_trans(proj2(Posted anchor Row))Saved). }
split.
{ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(opened_operand_bank input ctxt s0 k lower en opened entry final ev(n2w 2)msg fp msg _ child cr out
D Init (reached_trans _ _ _ _ _ _ Root Ro) Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))
Em Ee Cont K M Fe Se Low (or_intror(N.le_refl _)) Room (load_cell_word en msg 120) CodeRoom Open Gentry Keep
(reached_trans _ _ _ _ _ _ Root LocalStart) Ev' Cur' Fr Ptr (or_intror Paid) U Pairs (N.le_trans _ _ _ Time Cl) Body)as Bank.
unfold has_word in W1,W2;rewrite L in W1,W2.
pose proof Launch as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & saved &
_ & _ & _ & _ & _ & _ & _ & _ & _ & Mk & _ & _ & Fm).
unfold has_word in Mk;rewrite W2 in Mk;injection Mk as <-.
refine(creation_capture _ d t s last ev rec child cr mark mark2 rv lower Root Run Time Visit Call Exit Origin Fr0 Gap0
(proj2 Q) Fm W1 W2 _ _ _ Upper (ready_operand_data final t child cr Final Bank)).
- rewrite(f_equal snd Final:globals t=globals final);exact CurF.
- unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(band_observes_link child cr cr 48 Gap (or_introl eq_refl) ltac:(lia) ltac:(lia)));exact Cell48.
- unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(band_observes_link child cr cr 56 Gap (or_introl eq_refl) ltac:(lia) ltac:(lia)));exact Cell56. }
split.
{ intros a H;rewrite Upper;[exact(proj2(proj1 Q)a H)|].
destruct H as([(i & Small & ->)|Hi] & _);[rewrite Off by lia;lia|lia]. }
split.
{ exists s;refine(conj Visit(conj Q(conj Fits _)));intros i I;apply Upper;rewrite Off by lia;lia. }
split.
{ exists child,cr,msg,key.
split;[unfold active_child;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split.
{ unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(band_observes_link child cr cr 16 Gap (or_introl eq_refl) ltac:(lia) ltac:(lia))).
exact(proj1(proj2(proj2 Link))). }
split.
{ change(gas_cell t child 112=panSem.Word msg).
unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final);exact(eq_trans Pointer Ptr). }
assert(High:w2n child+280<=w2n(msg+n2w 32)%w)by(rewrite frame_slot_offset by lia;lia).
split.
- unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final),
(Watch _(band_observes_link child cr cr 40 Gap (or_introl eq_refl) ltac:(lia) ltac:(lia))).
exact(proj2(proj2(proj2 Link))).
- split.
+ unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact(proj1 Seed)|].
split;[now right|intro Bad;rewrite Bad,frame_slot_offset in High by lia;lia].
+ split;[exact High|].
intros anchor Site.
exact(proj1(Posted anchor (Tagged anchor Site))). }
exists child,cr,msg.
split;[unfold active_child;rewrite(f_equal snd Final:globals t=globals final);exact Ef|].
split;[rewrite(f_equal snd Final:globals t=globals final);exact CurF|].
split;[exact Fr|split;[exact Gap|split;[lia|split]]].
- assert(SlotsK:forall i,i<64 ->i<>32 ->gas_cell t cr i=gas_cell entry cr i).
{ intros i I Ne;unfold gas_cell;rewrite(f_equal fst Final:memory t=memory final).
exact(Watch _(band_observes_link child cr cr i Gap (or_introl eq_refl) I Ne)). }
unfold frame_link;rewrite !SlotsK by lia;rewrite(f_equal fst Final:memory t=memory final),Watch;[exact Link|].
split;[left;exists 0;split;[lia|now rewrite(proj1 WORD_ADD_0)]|].
intro Bad;apply(f_equal w2n)in Bad;rewrite frame_slot_offset in Bad by lia;lia.
- destruct(frame_open_buffer en opened ev (n2w 2) msg _ Me (ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord)))) Ee Cont K M Open)
as(other & [= <-] & _ & _ & Buffer).
assert(Buf:placed_frame_buffer entry child).
{ refine(buffer_fields_transfer opened entry child _ _ Buffer);[now rewrite Gentry|].
intros i I;unfold buffer_offset in I;apply Above;rewrite frame_slot_offset by lia;lia. }
pose proof(reached_trans _ _ _ _ _ _ Root LocalStart)as Hit.
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "evm_empty") D Hit (or_introl eq_refl))as Emp.
refine(buffer_data_transfer final t child Final _).
assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
exact(proj2(proj2(paid_start_buffer input ctxt s0 k lower entry final child cr out msg D Init Hit Emp Ev' Cur' Fr Gap Bottom Ptr Paid U Pairs
(N.le_trans _ _ _ Time(reached_subrun_clock _ _ _ _ _ _ _ _ LocalStart Run Body)) Body Buf))).
Qed.
End Qz2fda.

Module Qz2fdb.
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz2ee6 Qz2f9 Qz21c2 Qz2331 Qz2342 Qz2330 Qz22b1 Qz2404 Qz2343 Qz242d Qz1a59 Qzd59 Qz3 Qz1 Qz2ef7 Qz1cad Qz2f4d Qz2f6c Qz2f69 Qz2f49 Qz2f52 Qz18c1 Qz436 Qz1bf Qz46 Qze5 Qzd8a Qz1176 Qz1192 Qz2ed3 Qz17 Qz946 Qzdfe Qz90 Qz2ff Qz2f0b Qz2f0a Qz60f Qz7e Qz2f88 Qz1a3 Qz5 Qz1181 Qz1d Qz162 Qz4b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Local Opaque evaluate guest_table dispatcher guestAst.

Import extra.

Import ListNotations.

Definition deploy_for msg (d s:S):=exists bs pl rows n bo arr tx log builder fence first ca sender ev sp,
w2n sponge_frontier<=w2n bs /\lookup_indexes s bs pl rows n bo arr tx log builder msg fence first /\
created_key s bs tx msg fence first ca /\has_word s(strlit "contract_address")ca /\
storage_key_order bs tx /\frame_record ev /\active_child s ev /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
has_word s(strlit "sender_address")sender /\readable_key bs tx msg fence first s sender /\
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals d)(strlit "journal")=Some(ValWord log).

Lemma receipt_gas_index msg (d s t:S) ev:
deploy_for msg d s ->active_child s ev ->gas_step s t ev ->gas_locals s t ->deploy_for msg d t.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & child & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) Act (G & D & B & W) Names.
unfold active_child in Act,Ev;rewrite Act in Ev;injection Ev as <-.
assert(Outer:outer_frame s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(outer_effect s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj _(conj(created_key_regions s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first s t
(conj Act Ix)(proj1(proj2(proj2 Outer))) ltac:(rewrite G;reflexivity) D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold has_word;rewrite Names by(left;reflexivity);exact K.
- refine(conj Fr(conj _(conj _(conj Low(conj _(conj _(conj _ J))))))).
+ unfold active_child;rewrite G;exact Act.
+ rewrite G;exact Sp.
+ unfold has_word;rewrite Names by(right;reflexivity);exact Sender.
+ exact(readable_key_regions bs tx msg fence first s t sender Pass Key).

+ pose proof(proj1 I)as(hp & old & fresh & warm & Ptr & Align & Lim & _).
destruct I as(R & Reads & Fields & Links).
refine(indexed_table_heap_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp R Reads Fields Links _).
constructor;[exact Ptr|unfold heap_ptr_at;rewrite G;exact Ptr|exact Align|lia|rewrite G;reflexivity|rewrite G;reflexivity|exact D|exact B|].
intros a Range;apply (proj2(proj2(proj2 Outer)));left.
assert(H:w2n heap_limit<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
lia.
Qed.
Lemma receipt_alive_index msg input ctxt s0 k lower (d s z:S) b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->deploy_for msg d s ->
Qz7e.entry_call s(strlit "is_account_alive")Qz2330.warm_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
deploy_for msg d (set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) (vs & Args & Look & _) Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz2330.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
destruct(created_alive_post input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post & Pass & Scratch).
pose proof(created_key_keep en z bs tx msg fence first ca Pass
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
refine(conj Floor(conj(lookup_indexes_frame z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(created_key_keep z q bs tx msg fence first ca(preserve_reservations_frame z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order(conj Fr(conj _(conj (Scratch sp Sp)(conj Low(conj _(conj _(conj _ J)))))))))))).
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- change(active_child z ev);unfold active_child.
rewrite(is_account_alive_frame_keys en z _ (proj1 M) Run _ (or_introl eq_refl));exact Ev.
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- refine(readable_key_regions bs tx msg fence first s q sender _ Key).
intros X R;exists X;split;[|auto].
exact(preserve_reservations_frame z q _ _ _ _ _ eq_refl X(Pass X(preserve_reservations_frame s en _ _ _ _ _ eq_refl X R))).
- refine(indexed_transfer_tables_same_data z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl _).
exact(indexed_alive_post input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created)Addr
(indexed_transfer_tables_same_data s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I)).
Qed.
Lemma receipt_deploy_pass msg input ctxt s0 k lower (d s z:S) b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->deploy_for msg d s ->
Qz7e.entry_call s(strlit "account_deployable")Qz2330.warm_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
FLOOKUP(globals z)(strlit "journal")=FLOOKUP(globals d)(strlit "journal") ->
exists child,contract_for(set_var(strlit "deployable")val(set_locals(locals s)z))child msg.
Proof.
intros D start U P At M (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & ev & sp &
Floor & Ix & Created & K & Order & Fr & Ev & Sp & Low & Sender & Key & I & J) (vs & Args & Look & _) Run Time Jz.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz2330.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(preserve_reservations_frame s en bs tx msg fence first eq_refl)as Enter.
destruct(deploy_post input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr (created_key_keep s en bs tx msg fence first ca Enter Created)
(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as(Az & Post & Move).
pose proof(deploy_indexed input ctxt s0 k en z ev sp ca val lower bs pl rows n bo arr tx log builder msg fence first
D At U P Run Time Ev Sp Low Floor Order Addr (created_key_keep s en bs tx msg fence first ca Enter Created)
(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(indexed_transfer_tables_same_data s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl I))as Iz.
set(q:=set_var(strlit "deployable")val(set_locals(locals s)z)).
assert(MoveQ:Qz21c2.preserves_regions s q bs tx msg fence first).
{ intros X R;destruct(Move X(Enter X R))as(Y & Ry & Keep).
exists Y;exact(conj(preserve_reservations_frame z q _ _ _ _ _ eq_refl Y Ry)Keep). }
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender.
refine(conj Fr(conj Az(conj(indexed_transfer_tables_same_data z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Iz)(conj _(conj _(conj (eq_trans Jz J)(conj Floor(conj _(created_key_regions s q bs tx msg fence first ca MoveQ Created))))))))).
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Sender.
- exact(readable_key_regions bs tx msg fence first s q sender MoveQ Key).
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.

Theorem receipt_nonce_path msg input ctxt s0 k lower (a u en t:S) branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_body en ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped en ->reached gc_body en branch t ->(branch=gc_col \/branch=gc_rest2) ->
(forall w s,reached gc_body en gc_rest1 w ->evaluate(warm_call,w)=(None,s) ->deploy_for msg a s) ->
exists child,contract_for t child msg.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(nonce_branch_path en t branch (proj1 M) At Arms)as(w & Enter & Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite warm_shape,alive_shape in E,Path.
destruct(Qz18c1.path_seq _ _ _ _ _ _ Path eq_refl)as(s & Warm & Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(mapped_preserved _ _ _ _ Warm Mw)as Ms.
destruct(nonce_bind _ _ _ _ _ _ _ Tail)as(b & ls & rt & v & z & Call & Body & Sh & Ty & Rest).
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(receipt_alive_index msg input ctxt s0 k lower a s z b ls rt v D U P
(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in *.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Body Ms).
pose proof Post as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & ev & sp &
_ & _ & _ & _ & _ & _ & Active & _).
destruct(nonce_after_alive ev q t Mq Active Rest)as(x & Reach & Gas & Names & PathX).
pose proof(receipt_gas_index msg a q x ev Post Active Gas Names)as X.
unfold deploy_site in PathX,Reach.
destruct(nonce_bind _ _ _ _ _ _ _ PathX)as(p & l & ty & val & last & Inp & Check & Shape & Ty2 & End).
pose proof(Qz18c1.path_at _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Q Reach)
(continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(receipt_deploy_pass msg input ctxt s0 k lower a x last p l ty val D U P
(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach) X Inp Check ltac:(lia) _).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After (proj1 journal_globals_fixed)).
Qed.
End Qz2fdb.

Module Qz2fdc.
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
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz1cb5 Qz2f9 Qz232b Qz2330 Qz22b1 Qz2401 Qz23b5 Qz2447 Qz242d Qz1a59 Qz17dc Qzdb Qz3 Qz1 Qz1cad Qz2f15 Qz2f73 Qz2ee2 Qz2f70 Qz2f13 Qz2f4a Qz2f43 Qz1f27 Qz2efe Qz2f44 Qz2eff Qz17c2 Qz1853 Qz436 Qzd91 Qz1bf Qz46 Qze5 Qz1cb4 Qz1cb1 Qzd8a Qz22 Qz1176 Qz1192 Qz1f25 Qz2ed3 Qz1f2a Qz17 Qz946 Qzdfe Qz2ff Qz2f0b Qz2f0f Qz2ee1 Qz2f0a Qz60f Qz2e4 Qz7e Qz50 Qz51 Qz2f88 Qz2fdb Qz843 Qz1a3 Qz5 Qz1181 Qz1d Qz162 Qzde9 Qz2f3f Qz64.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Definition receipt_entry msg (a s:S) ev:=exists bs pl rows n bo arr tx log builder fence first ca,
frame_record ev /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
gas_cell s ev 168=gas_cell s msg 152 /\linked_slot s msg 152 /\
has_word s(strlit "contract_address")ca /\created_key s bs tx msg fence first ca /\
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first /\w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
has_word s(strlit "sender_address")sender /\readable_key bs tx msg fence first s sender /\
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).

Lemma receipt_warmed_index msg (a s t:S) ev:mapped s ->receipt_entry msg a s ev ->
evaluate(warm_call,s)=(None,t) ->deploy_for msg a t.
Proof.
intros M (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca &
Fr & Ev & Link & Tr & K & Key & I & Floor & Order & sp & sender & Sp & Low & Name & Read & Fields & J) Run.
destruct(creation_warm_lookup s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)
as(Names & KeyT & It & Move).
destruct(creation_setter_view s t ev (load_table(memory s)ev 168) ca M K Ev
(conj(scalar_frame_access s ev 168 M Fr ltac:(lia) eq_refl)(load_cell_word s ev 168)) Run)
as(en & fin & rv & Entry & Exit & _ & _ & _ & _ & Call).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca,sender,ev,sp.
pose proof(creation_warm_indexed s t ev bs pl rows n bo arr tx log builder msg fence first ca
M Fr Ev Link Tr K Key I Fields Run)as Post.
refine(conj Floor(conj It(conj KeyT(conj _(conj Order(conj Fr(conj _(conj _(conj Low(conj _
(conj (readable_key_regions bs tx msg fence first s t sender Move Read)(conj Post J)))))))))))).
- unfold has_word;rewrite Names;exact K.
- unfold active_child;rewrite(f_equal globals Exit:globals t=globals fin),
(htab_set_frame_keys en fin _ (proj1 Me) Call _ (or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
- rewrite(f_equal globals Exit:globals t=globals fin),
(htab_set_frame_keys en fin _ (proj1 Me) Call (strlit "scratch_ptr") ltac:(unfold frame_keys;cbn[List.map List.In];tauto)),
(f_equal globals Entry:globals en=globals s);exact Sp.
- unfold has_word;rewrite Names;exact Name.
Qed.

Theorem receipt_from_sender input ctxt s0 k lower(a u h w:S) ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped h ->named_indexed_sender a h ev bs tx msg fence first ->reached gc_body h gc_rest1 w ->
creation_warm_row w ev /\
(forall ca,has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->
linked_slot h msg 152 ->receipt_entry msg a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M
(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & LoSp & Le & Link & Tables & J) Rw.
destruct(warming_origin h w M Rw)as(x & p & ls & rt & rv & z & Path & Enter & Body & Frame & LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(readable_sender_path h x ev bs tx msg fence first (proj1 M) Fr Ev Emp Target ltac:(lia) Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity) D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
assert(Phase:readable_phase true x tx addr).
{ destruct(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(key_facts_of_lookup x bs tx addr (proj2(proj2 Ix))(band_lookup_key x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Into.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(lookup_indexes_frame x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:readable_key bs tx msg fence first c addr).
{ refine(readable_key_regions bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(preserve_reservations_frame x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
destruct(creator_getter_cells input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move & Post & Cells & Linked).
pose proof(lookup_indexes_frame z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:gas_cell w ev 168=gas_cell w msg 152).
{ split;[exact(creation_runtime_row w ev bs pl rows n bo arr tx log builder msg fence first (proj1 Iw) W)|].
intros ca Ca Created Init.
assert(Tr:linked_slot w msg 152).
{ apply(warm_link_data z w msg Frame);apply Linked;apply(warm_link_data x c msg eq_refl).
refine(warm_link_below h x bs pl rows n bo arr tx log builder msg fence first hp (proj1 Idx)(proj1 Ix) Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(get_account_frame_keys c z _ (proj1 Mc)Body _ (or_introl eq_refl)).
change(active_child x ev);unfold active_child;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path warming_head warming_clear warming_closed gc_body warming_spine h w gc_rest1 (proj1 M) Rw eq_refl)as Route.
unfold has_word;rewrite(caller_path_keeps (strlit "contract_address") _ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(created_key_keep z w bs tx msg fence first ca(preserve_reservations_frame z w _ _ _ _ _ Frame)
(created_key_keep c z bs tx msg fence first ca Move
(created_key_keep x c bs tx msg fence first ca(preserve_reservations_frame x c _ _ _ _ _ eq_refl)
(created_key_regions h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+ rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(get_account_returns_scratch c z sp rv (path_mapped _ _ _ _ M Child) Spx Body).
+ split;[exact LoSp|]. split;[|split;[|split;[|exact J]]].
* unfold has_word;rewrite LocalSender;exact KeyAt.
* refine(readable_key_regions bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(preserve_reservations_frame z w _ _ _ _ _ Frame X(Move X R)).
* assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(heap_ptr_at x hp);unfold heap_ptr_at;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia. }
destruct Tables as(Rm & Reads & Fields & Links).
pose proof(indexed_table_heap_frame h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(indexed_transfer_tables_same_data z w _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame) _).
destruct Kc as[Sep|Contract].
-- exact(indexed_getter_separated input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(creation_account input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Contract Floor Body ltac:(lia))). }
change(gas_cell(state_frame w)ev 168=gas_cell(state_frame w)msg 152);rewrite Frame.
change(gas_cell z ev 168=gas_cell z msg 152);rewrite(Cells 152 ltac:(lia)).
change(gas_cell z ev 168=gas_cell x msg 152).
assert(MsgX:gas_cell x msg 152=gas_cell h msg 152).
{ unfold gas_cell;apply Writes;left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
rewrite MsgX,<-Link.
destruct Clear as(G & _ & _ & Keep).
transitivity(gas_cell x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo & Roof & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
exact(readable_account_high input ctxt s0 k c z rv (ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into (proj1 Ic) addr (readable_frame true x c tx addr eq_refl Phase) Addr Spx ltac:(lia) ltac:(lia) U P Body ltac:(lia)).
- unfold gas_cell;apply Keep;intros i In E;apply Qz64.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in In;lia.
Qed.

Definition receipt_sender_site (a u:S) msg :=
forall (second:bool) e h ev rec w last,
reached frame_dispatch_call a (creation_handler second)e ->state_frame e=state_frame a ->
reached(creation_handler second)e gc_rest2 h ->qbb a ev rec h ->
reached gc_rest2 h sc_call w ->
evaluate(gc_rest2,h)=(Some(panSem.Return(ValWord(n2w 1))),last) ->
state_frame u=state_frame last ->
forall en,reached(creation_handler second)e gc_body en ->reached gc_body en gc_rest2 h ->
exists owner bs tx fence first ca,named_indexed_sender a en owner bs tx msg fence first /\
has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152.

Theorem receipt_contract_from_sender input ctxt s0 k lower (a u:S) msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
receipt_sender_site a u msg ->receipt_contract_site a u msg.
Proof.
intros D start U P Site Run Low Sender second e h ev rec w last handler Handler Ea AtH Ih Sc Rlast Final.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
change(reached(creation_handler second)e gc_rest2 h)in AtH.
destruct(handler_nonce_origin second e h (proj1 Me)AtH)as(en & Entry & Path).
pose proof(path_mapped _ _ _ _ Me Entry)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler Entry)as Gc.
destruct(Sender second e h ev rec w last Handler Ea AtH Ih Sc Rlast Final en Entry Path)
as(owner & bs & tx & fence & first & ca & Tables & Addr & K & Link).
assert(Warm:forall b s,reached gc_body en gc_rest1 b ->evaluate(warm_call,b)=(None,s) ->deploy_for msg a s).
{ intros b s Hit Body.
pose proof(proj2(receipt_from_sender input ctxt s0 k lower a u en b owner bs tx msg fence first
D U P Site Gc Run Low Men Tables Hit) ca Addr K Link)as Index.
exact(receipt_warmed_index msg a b s owner (path_mapped _ _ _ _ Men Hit) Index Body). }
destruct(receipt_nonce_path msg input ctxt s0 k lower a u en h gc_rest2 D U P Site Gc Run Low Men Path
(or_intror eq_refl) Warm)as(actual & Contract).
pose proof Contract as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Active & _).
pose proof(proj1(proj1(proj1(proj1 Ih))))as Ev;unfold active_child in Active,Ev;rewrite Active in Ev;injection Ev as <-.
exact Contract.
Qed.
End Qz2fdc.

Module Qz2fdd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qz1cb5 Qz222e Qz225b Qz24b8 Qz3 Qz1 Qz436 Qz22 Qz1ebf Qz1192 Qz17 Qz946 Qz2ff Qz60f Qz7e Qz2041 Qz1a3 Qzdea Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

(* The key may come from a different message witness. Its two table
   memberships only depend on the block and transaction handles. *)
Definition receipt_query {F}(s:state 64 F)bs tx key:=
separated_block_account_key bs key \/
(table_resident_key_at s tx 8 20 key /\table_resident_key_at s bs 72 20 key).

Theorem receipt_getter_record input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
w2n sponge_frontier<=w2n bs ->
forall key,receipt_query s bs tx key ->has_word s(strlit "addr")key ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
records_effect bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Query Ka Ix.
destruct Query as[Separated|(TxKey & BlockKey)].
{ assert(L:lookup_key s bs tx key).
{ destruct Separated as[Lo|Hi];[exact(paid_low_key s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
destruct(key_facts_of_lookup s bs tx key (proj2(proj2 Ix)) L)as(Tx & Bl).
exact(account_records_effect input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Tx Bl Ka (proj1 Ix)). }
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(declaration_domain guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
refine(returning_account_frame_k input ctxt initial k(function_body guestFn_get_account)s s t ret
(records_effect bs pl rows n bo arr tx log builder msg fence first s)
D Visit(reached_root _ _)(records_frame bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl) _ _ _ _ Run).
- intros u v E A;exact(records_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(records_frame bs pl rows n bo arr tx log builder msg fence first u v (proj1 A) E)).
- intros u((hp & _ & _ & _ & H & Al & Hi & B & T & Fm & Mf & End & _) & _).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next A Fr.
pose proof(runtime_heap_frame u v bs pl rows n bo arr tx log builder msg fence first hp next (proj1 A)Fr)as Rv.
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(records_trans bs pl rows n bo arr tx log builder msg fence first s u v A
(records_heap_words bs pl rows n bo arr tx log builder msg fence first u v hp (proj1 A)Rv H Dom Byte _)).
intros addr _;exact(Keep addr).
- intros en last v At Fr Ad A Opt.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Run Opt)as Ck.
exact(records_trans bs pl rows n bo arr tx log builder msg fence first s en last A
(local_resident_records input ctxt initial k en last v lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit At) U P Opt ltac:(lia) Sponge key
(table_resident_key_frame s en tx 8 20 key Fr TxKey)
(table_resident_key_frame s en bs 72 20 key Fr BlockKey) (Ad key Ka) (proj1 A))).
Qed.
End Qz2fdd.

Module Qz2fde.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cb5 Qz222e Qz2252 Qz1f43 Qz242d Qz2257 Qz1ca3 Qzf0a Qzdb Qz3 Qz1 Qze7e Qz13ce Qz436 Qz1bf Qze5 Qzd8a Qz473 Qz113c Qz1192 Qz45b Qz2edb Qz1f2a Qz11b4 Qz17 Qz2ff Qz2f08 Qz2f3c Qz2f0f Qz60f Qz31f Qz7e Qz50 Qz2fdd Qz2041 Qz1a3 Qzd6c Qz5 Qz1d Qz1a2 Qz1ad2 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma receipt_lookup_word input ctxt s0 k lower (x z:S) bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->
Qz7e.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
w2n sponge_frontier<=w2n bs ->lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
(receipt_query x bs tx key \/ lookup_key x bs tx key) ->has_word(set_locals ls(dec_clock x))(strlit "addr")key ->
gas_cell z msg 32=gas_cell x msg 32.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg.
destruct Enter as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct Query as[Query|K].
2:{ destruct(key_facts_of_lookup en bs tx key (proj2(proj2 Ien))
(lookup_key_data x en _ _ _ K eq_refl eq_refl eq_refl))as(Tx & Bl).
exact(proj1(proj2(account_records_effect input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Tx Bl Arg (proj1 Ien)))). }
assert(Q:receipt_query en bs tx key).
{ destruct Query as[Low|(Tx & Bl)];[now left|right].
exact(conj(table_resident_key_frame x en _ _ _ _ eq_refl Tx)(table_resident_key_frame x en _ _ _ _ eq_refl Bl)). }
destruct(receipt_getter_record input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D Rp U P Run Lz Floor key Q Arg Ien)as(_ & Kept & _).
exact Kept.
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(no_dispatch_nonfee_error(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex (proj1 Mx) Run).
Qed.

Lemma sender_lookup_word input ctxt s0 k lower op (h x z:S) ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
w2n sponge_frontier<=w2n bs ->
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
reached(funds_setup op)h site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
Qz7e.entry_call x(strlit "get_account")args p ls rt ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,gas_cell h ev 112=panSem.Word pm /\ operand_safe ev(pm+n2w 32)%w /\
gas_cell h pm 32=panSem.Word addr /\ (op=241 ->gas_cell x pm 32=panSem.Word addr) /\
readable_key bs tx msg fence first x addr) ->
gas_cell z msg 32=gas_cell x msg 32.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(sender_lookup_address op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr & Key & Arg).
exact(receipt_lookup_word input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr
D U P Rp Lz (path_mapped _ _ _ _ M At) Entry Run Fl Floor Ix
(or_introl(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))) Arg).
Qed.

Lemma paid_sender_site_word input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
sender_site site=true ->calls_here site(strlit "get_account")args ->
forall x p ls rt r z,reached(funds_setup op)e site x ->
Qz7e.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
gas_cell z msg 32=gas_cell x msg 32.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(paid_handler_pass input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Reg).
destruct(cut_invocation_anchor a u e x z funds_mark _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz & Rp).
refine(sender_lookup_word input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz Run Fl (proj1 Lay) Op Me Fr _ At Yes Here En Ix _).
- unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(runtime_readable_sender op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a x addr Reg Key)).
Qed.
End Qz2fde.

Module Qz2fdf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2324 Qz2433 Qz242d Qz3 Qz2f12 Qz2f11 Qz2f1b Qz436 Qz1bf Qze5 Qz400 Qz1cab Qz45f Qz1f2a Qz17 Qzdfe Qz2ff Qz2f0b Qz2fb4 Qz2f0f Qz2f0a Qz60f Qz7e Qz2fc7 Qz2fc5 Qz2e67 Qz2fde Qz1a3 Qz5 Qz1d Qz2f3f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma creation_setup_word input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
Qz2f1b.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
launch_cell e ev rec msg 32 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:receipt_root e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor). }
refine(creation_prefix_cell msg 32 start e pre e d ev rec r (or_intror(receipt_root_low e msg Msg)) C Root M Fr Gap _
(creation_pair_cell e ev rec d msg 32 (or_intror(conj Msg eq_refl)) M Scratch Fr Gap) (conj(proj1 Seed)eq_refl) Run Flow).
intros site f args (-> & ->) Here x p ls rt rv z At (Live & Slot0) Enter Body Fl.
destruct Seed as(I & (Idx & Target) & _).
split.
- refine(proj1(readable_above_anch input ctxt s0 k lower a u e e ev rec create_mark (function_body guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(creation_runtime start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret
C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite <-Slot0.
destruct(cut_invocation_anchor a u e x z create_mark (function_body guestFn_op_create) site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
destruct(creation_reached_cells start e x ev rec site args C Root M Fr Gap I At Here)as((Outer & Slot) & V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(outer_effect e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells & Pass).
destruct Outer as(Dom & B & Keys & Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(runtime_readable_sender 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl
(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>readable_key_regions bs tx msg fence first e x addr Pass))
as(pm & key & Ptr & Safe & Old & Now & Mode).
destruct(readable_create_argument e x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode))))) Slot)as(addr & Addr & Key).
exact(receipt_lookup_word input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ M At) Enter Body Fl Floor Ix
(or_introl(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))) Addr).
Qed.
End Qz2fdf.

Module Qz2fe0.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz242d Qzdb Qz2f77 Qz2f74 Qz2f13 Qz437 Qz13ce Qz17c2 Qz436 Qz1bf Qze5 Qz113c Qz22 Qz1ba9 Qz1192 Qz1c94 Qz1c95 Qz400 Qz2ed3 Qz1f24 Qz17 Qz2ff Qz60f Qz7e Qz50 Qz51 Qz2f88 Qz2fdc Qz1a3 Qz5 Qz1181 Qz1d Qz1175 Qz1173 Qz889 Qz5f Qz2324 Qz1cad Qz2f73 Qz22b1 Qz1 Qz45f Qz2fdf Qz2fc5 Qz2f3f.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import ListNotations.

Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).

Lemma receipt_handler_sender input ctxt s0 k lower (a u:RunState) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer a ev ->guest_arenas a ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->gas_cell a ev 168=gas_cell a msg 152 ->
linked_slot a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
forall d e,reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->launch_cell e ev rec msg 32 pre) /\
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity. }
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.

pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(indexed_transfer_tables_same_data a e bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
split.
{ exact(creation_setup_word input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))). }
intros en AtG.
pose proof(handler_indexed_fields input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(handler_sender_indexed input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) Journal G)as(Prefix & Sender).
assert(Le:gas_cell e ev 168=gas_cell e msg 152).
{ change(gas_cell(state_frame e)ev 168=gas_cell(state_frame e)msg 152);rewrite Ea;exact Link. }
destruct(Sender en AtG)as(Src & Warm & Transport & ca & Arg & Owned).
split;[exact(Warm Le)|exists ca;exact(conj Arg(conj Owned (Transport(warm_link_data a e msg Ea Init))))].
Qed.

Lemma receipt_handler_contract input ctxt s0 k lower (a u:RunState) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer a ev ->guest_arenas a ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->gas_cell a ev 168=gas_cell a msg 152 ->
linked_slot a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
receipt_contract_site a u msg.
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
refine(receipt_contract_from_sender input ctxt s0 k lower a u msg D U P Site Body Low _).
intros d e h owner r w last Handler Ea AtH Ih Sc Rlast Final en AtG Hit.
destruct(proj2(receipt_handler_sender input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links d e Handler Ea) en AtG)as(Seed & ca & Rest).
exists ev,bs,tx,fence,first,ca;exact(conj Seed Rest).
Qed.
End Qz2fe0.

Module Qz2fe1.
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
Import HostMemory.
Import extra.
Import Qz22b1 Qz23f7 Qz1 Qz1cad Qz2f73 Qz1f27 Qz13ce Qz17c2 Qz1bf Qzd8a Qz17 Qz2ff Qz60f Qz7e Qz2f88 Qz2fdb Qz2f87 Qz2fdc Qz1a3 Qz5 Qz1d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem receipt_child_launch input ctxt s0 k lower (a u en h w t:S) ev rec r bs tx msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
reached gc_body en gc_rest2 h ->executing_stack_state h ev rec ->
reached gc_rest2 h sc_call w ->evaluate(gc_rest2,h)=(r,t) ->create_flow r ->
launch_for w msg.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link AtH Stack Sc Run Flow.
assert(Ready:forall w,reached gc_body en gc_rest1 w ->receipt_entry msg a w ev).
{ intros w0 At;exact(proj2(receipt_from_sender input ctxt s0 k lower a u en w0 ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached gc_body en branch h ->(branch=gc_col \/branch=gc_rest2) ->
exists child,contract_for h child msg).
{ intros branch h0 At Kind;refine(receipt_nonce_path msg input ctxt s0 k lower a u en h0 branch
D U P Site R Body Low M At Kind _).
intros w0 s Hit Warm;exact(receipt_warmed_index msg a w0 s ev (path_mapped _ _ _ _ M Hit)(Ready w0 Hit)Warm). }
destruct(Contract _ _ AtH (or_intror eq_refl))as(child & Packet).
pose proof Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Named & _).
pose proof(proj1(proj1 Stack))as Active.
unfold active_child in Named,Active;rewrite Active in Named;injection Named as <-.
exact(flow_contract_for msg input ctxt s0 k lower a u h w t ev rec r D U P Site
(reached_trans _ _ _ _ _ _ R AtH) Body Low Packet Stack Sc Run Flow).
Qed.
End Qz2fe1.

Module Qz2fe2.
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
Import HostMemory.
Import extra.
Import Qz2f9 Qz464 Qz2330 Qz22b1 Qz1a59 Qz24b8 Qzdb Qz3 Qz1 Qz1cad Qz2efc Qz2f00 Qz2eff Qze7e Qz1bf Qze5 Qz248 Qz2ed3 Qz1f2a Qz17 Qz2ff Qz60f Qz1686 Qz31f Qz7e Qz2fca Qz2fdc Qz1233 Qzc2c Qz2041 Qz1684 Qz1a3 Qz1161 Qz5 Qz100d Qz1d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma receipt_read_seed msg (a s:S) ev:
receipt_entry msg a s ev ->creation_read_entry s ev.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca &
Fr & Ev & Link & Tr & K & Key & I & Floor & Order & sp & sender & Sp & Low & Name & Read & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
do 9 (split;[assumption|]). exists sp,sender;exact(conj Sp(conj Low(conj Name Read))).
Qed.

Lemma creation_alive_word msg input ctxt s0 k lower (a u s o:S) ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->receipt_entry msg a s ev ->
calls_here site(strlit "is_account_alive")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s(pointer_bank_at msg 32 s o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (Ix0 & Slot) Enter Body Fl.
split;[exact(direct_alive_readable input ctxt s0 k lower a u s o ev rec gc_m2 gc_rest1 site args
D U P Site R DRun Low M Fr Gap Here (creation_alive_seed s ev M (receipt_read_seed msg a s ev Seed))
x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite <-Slot.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz2330.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & _ & _ & _ & _ & Rest)].
2:{ exfalso;exact(no_call_reach _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct(receipt_warmed_index msg a s w ev M Seed Warm)as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & child & sp & Floor & Ix & Created & K & _).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(no_dispatch_nonfee_error(strlit "is_account_alive")ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock w)) z ex (proj1 Mx) Body). }
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz2330.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(lookup_indexes_frame w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep w en bs tx msg fence first ca (preserve_reservations_frame w en _ _ _ _ _ eq_refl)Created)as Cx.
destruct(created_key_reads en bs tx msg fence first ca Cx(proj2(proj2 Index)))as(Tx & Bl).
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
cbn[function_body body guestFn_is_account_alive]in V,Body.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ V Body)
as(values & b & l & ty & val & mid & last & Eval & Lk & AtB & Read & Tail & Post & Frame & ClockEq).
cbn[extra.OPT_MMAP eval]in Eval;assert(Ka:has_word en(strlit "addr")ca)by exact Addr;rewrite Ka in Eval;injection Eval as <-.
assert(Fo:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
assert(C:panSem.code en=guest_table)by exact(proj1 Mx).
unfold lookup_code in Lk;rewrite C,Fo in Lk;destruct(_ && _)%bool in Lk;[injection Lk as <- <- <-|discriminate Lk].
lazymatch type of Read with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(evaluate_clock _ _ _ _ Post)as Ct;cbn[set_var set_locals clock]in Ct.
assert(Tm:lower<=clock mid).
{ lia. }
pose proof(local_resident_records input ctxt s0 k y mid val lower bs pl rows n bo arr tx log builder msg fence first
D AtB U P Read Tm Floor ca (table_resident_key_frame en y _ _ _ _ eq_refl Tx)
(table_resident_key_frame en y _ _ _ _ eq_refl Bl) eq_refl
(runtime_tables_data en y _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Index)eq_refl eq_refl eq_refl))as G.
lazymatch type of Post with evaluate(?q,?st)=_=>set(tail:=q)in Post;set(sx:=st)in Post end.
pose proof(mapped_preserved _ _ _ _ Read Mx)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check sx last _ (proj1 My) Post)as Data.
unfold gas_cell;rewrite(f_equal memory Frame:memory z=memory last),(f_equal fst Data:memory last=memory mid).
exact(proj1(proj2 G)).
Qed.
End Qz2fe2.

Module Qz2fe3.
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
Import HostMemory.
Import extra.
Import Qz1002 Qzdf0 Qzdb Qz3 Qz1cad Qz2e57 Qz2eec Qz1f27 Qz2eee Qz1569 Qz437 Qz1bf Qze5 Qz248 Qz22 Qz45b Qz1f25 Qz17 Qz944 Qz2ff Qz60f Qz63b Qz31f Qz7e Qz2fce Qz2fcc Qz2fca Qz1233 Qz1a3 Qz5 Qz100d Qz1d Qzdf1.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma creation_child_word msg input ctxt s0 k lower (a u h o:S) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
w2n(msg+n2w 32)%w+8<=scratchStart ->frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "child_message")args ->
preserves_lexical_invocation(before_mark mark body)h(pointer_bank_at msg 32 h o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Below Fe Gap Here x p ls rt r z Route (Ix & Fits) Enter Body Fl.
split;[exact(direct_child_message input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)|].
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
pose proof(reached_exit_clock _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(cm_call_arenas start a frame_dispatch_call lower site' x args Map
(Qz437.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(child_entry_arguments(dec_clock x)vs p ls rt Look)as(-> & gas & bank & Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct(constructed_child_message_footprint(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
rewrite <-Fits;unfold gas_cell;apply Outside;left;lia.
Qed.

Theorem creation_recipient_launch msg input ctxt s0 k lower (a u en o t:S) ev rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart ->
creation_bank_writers msg 32 en o ev rec ->
(forall h,reached gc_body en gc_rest2 h ->forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation(before_mark sc_mark gc_rest2)h(pointer_bank_at msg 32 h o ev rec)site(strlit "increment_nonce")args) ->
qbb o ev rec en ->evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
pointer_bank_at msg 32 en o ev rec t \/creation_launch_bank_at msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low Me Fr Gap Below Writers Inc Init Run Flow.
refine(creation_launch_cell msg 32 en o t ev rec r Me Fr Gap (or_intror Below)
(creation_to_nonce_at msg 32 en o ev rec Me Fr Gap (or_intror Below) t r Writers Init Run Flow) _ Flow).
intros h At site f args Name Here;unfold tail_effect,create_inc in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc h At site args Here).
- exact(creation_child_word msg input ctxt s0 k lower a u h o ev rec sc_mark gc_rest2 site args D U P Site
(reached_trans _ _ _ _ _ _ R At) Body Low Below Fr Gap Here).
Qed.
End Qz2fe3.

Module Qz2fe4.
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
Import HostMemory.
Import extra.
Import Qz2f9 Qz2331 Qz2330 Qz22b1 Qz1a59 Qz3 Qz1cad Qz2efb Qz2f4d Qz2f0e Qz2f0d Qz2f00 Qz2eff Qz1bf Qze5 Qz248 Qz2ed3 Qz1f2a Qz17 Qz946 Qz944 Qz2ff Qz60f Qz1686 Qz31f Qz7e Qz2fe2 Qz2fdb Qz2fca Qz2fdc Qz1233 Qz1684 Qz1a3 Qz5 Qz100d Qz1d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_deploy_word msg input ctxt s0 k lower (a u s o:S) ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->receipt_entry msg a s ev ->
calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s(pointer_bank_at msg 32 s o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (Ix0 & Slot) Enter Body Fl.
split;[exact(direct_account_deployable input ctxt s0 k lower a u s o ev rec gc_m2 gc_rest1 site args
D U P Site R DRun Low M Fr Gap Here (creation_deploy_seed input ctxt s0 k lower a u s ev D U P Site R DRun Low M (receipt_read_seed msg a s ev Seed))
x p ls rt r z Route Ix0 Enter Body Fl)|].
rewrite <-Slot.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz2330.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite warm_shape,alive_shape in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(receipt_alive_index msg input ctxt s0 k lower a w fin b l ty val D U P
(reached_trans _ _ _ _ _ _ Site Hit)(mapped_preserved _ _ _ _ Warm M)
(receipt_warmed_index msg a s w ev M Seed Warm) E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in *.
pose proof Post as(bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & log0 & builder0 & f0 & i0 & ca0 & sender0 & child & sp0 & _ & _ & _ & _ & _ & _ & Active & _).
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Call (mapped_preserved _ _ _ _ Warm M)).
destruct(deploy_after_alive child q x site args Mq Active Rest Here)as(G & Names & ->).
destruct(receipt_gas_index msg a q x child Post Active G Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & owner & sp &
Floor & Ix & Created & K & Order & Owner & Ev & Sp & SpLow & _).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz2330.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in *.
pose proof(preserve_reservations_frame x en bs tx msg fence first eq_refl)as Enter.
exact(proj1(deploy_post_word input ctxt s0 k en z owner sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Rp) U P Body Lz Ev Sp SpLow Floor Order Addr (created_key_keep x en bs tx msg fence first ca Enter Created)
(lookup_indexes_frame x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))).
Qed.
End Qz2fe4.

Module Qz2fe5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2f9 Qz232b Qz2447 Qz242d Qz3 Qz1cad Qz2ee8 Qz2f43 Qz2f47 Qz2f45 Qz1bf Qz248 Qz1f2a Qz17 Qz2ff Qz2f0b Qz2f0a Qz60f Qz31f Qz7e Qz2fca Qz2fde Qz1233 Qz1a3 Qz5 Qz100d Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Lemma creation_sender_word input ctxt s0 k lower (a u h o:S) ev rec bs tx msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->named_sender h ev bs tx msg fence first ->
calls_here site(strlit "get_account")args ->
preserves_lexical_invocation(before_mark gc_m1 gc_body)h(pointer_bank_at msg 32 h o ev rec)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Gap
(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & _)
Here x p ls rt r z Route (Ix0 & Slot) Enter Body Fl.
split.
{ refine(direct_get_account input ctxt s0 k lower a u h o ev rec gc_m1 gc_body site args
Decl U P Site R DRun Low M Fr Gap Here (sender_runtime h M _) x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto. }
rewrite <-Slot.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(creation_sender_path h x site args (proj1 M) At Here)as(Path & ->).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(readable_sender_path h x ev bs tx msg fence first (proj1 M) Fr Ev Emp Target ltac:(lia) Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity) D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct(cut_invocation_anchor a u h x z gc_m1 gc_body site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
exact(receipt_lookup_word input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first sender_args p ls rt r addr
Decl U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ M At) Enter Body Fl Floor Ix
(or_introl(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))) Addr).
Qed.
End Qz2fe5.

Module Qz2fe6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2f9 Qzdb Qz3 Qz1cad Qz2eff Qz46 Qz248 Qz1f2a Qz17 Qz2e4 Qz1686 Qz31f Qz2fca Qz2fdc Qz1233 Qz1684 Qz1161 Qz5 Qz67b Qz9fd Qz100d Qz25f4.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.
Lemma creation_warm_word a (s o:S) ev rec site args msg:
mapped s ->w2n rec+104<=w2n ev ->receipt_entry msg a s ev ->
calls_here site(strlit "warm_address")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s(pointer_bank_at msg 32 s o ev rec)site(strlit "warm_address")args.
Proof.
intros M Gap (bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca &
Fe & Ev & Link & Tr & K & Key & I & _) Here x p ls rt r z Route (Ix & Fits) Enter Body Fl.
split;[exact(creation_warm_invocation s o ev rec site args M Fe Gap
(creation_runtime_row s ev bs pl rows n bo arr tx log builder msg fence first (proj1 I) Link)
Here x p ls rt r z Route Ix Enter Body Fl)|].
change(lreach (Seq(panLang.Call(Some(None,None))(strlit "warm_address")
[Var Local(strlit "contract_address")])after_create_warm)s site x)in Route.
assert(E:x=s).
{ destruct(lreach_seq_inv _ _ _ _ _ Route)as[[_ E]|[L|(u & _ & L)]];[exact E| |].
- destruct(lreach_call_inv _ _ _ _ _ _ L)as[[_ E]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[exact E|discriminate Eq].
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs & _ & Look & _).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
set(en:=set_locals ls(dec_clock s))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm en z ex(proj1 M)Body). }
pose proof(runtime_tables_data s en _ _ _ _ _ _ _ _ _ _ _ _ (proj1 I) eq_refl eq_refl eq_refl)as RM.
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & BT & TF & FM & MF & FH & _ & _ & _ & _ & Warm & Gr & _ & Bounds).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_ & Slot) & _).
change(gas_cell s msg 152=Word(table_address peer))in Slot.
assert(S168:gas_cell en ev 168=Word(table_address peer))by exact(eq_trans Link Slot).
assert(Member:List.In peer((old++fresh)++(peer::peers)))by(apply in_or_app;right;now left).
pose proof(Bounds fence (w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(Lo & Span & Top).
assert(Away:apart_from (fun c len=>c=fence /\len=w2n first-w2n fence)peer).
{ intros c len d n0 (-> & ->) Seg;refine(proj2(proj1 Gr _ Member)_ _ _ _ _ Seg).
right;split;reflexivity. }
refine(warm_address_keeps_segment en z ev hp peer addr rv fence (w2n first-w2n fence) M Ev
(conj (scalar_frame_access en ev 168 M Fe ltac:(lia) eq_refl) S168) Addr(proj1(proj1 Gr _ Member))Hp Lim Body
Lo Span Top (proj1(apart_as_segments _ _)Away _ _ (conj eq_refl eq_refl)) _ _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qz2fe6.

Module Qz2fe7.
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
Import HostMemory.
Import extra.
Import Qz22b1 Qz1 Qz1cad Qz2e57 Qz2f73 Qz1f27 Qz2f45 Qz17c2 Qz1bf Qz248 Qz45b Qz1f25 Qz17 Qz2ff Qz60f Qz31f Qz7e Qz2f88 Qz2fe2 Qz2fe3 Qz2fe4 Qz2fce Qz2fe5 Qz2fe6 Qz2fdb Qz2fca Qz2e67 Qz2fdc Qz1233 Qz1a3 Qz5 Qz1d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition creation_nonce_words (en o:S) ev rec msg:=
forall branch h root,(branch=gc_col /\root=gc_col \/branch=gc_rest2 /\root=before_mark sc_mark gc_rest2) ->
reached gc_body en branch h ->(exists child,contract_for h child msg) ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation root h(pointer_bank_at msg 32 h o ev rec)site(strlit "increment_nonce")args.

Theorem indexed_creation_launch input ctxt s0 k lower (a u en o t:S) ev rec r bs tx msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->named_indexed_sender a en ev bs tx msg fence first ->
has_word en(strlit "contract_address")ca ->created_key en bs tx msg fence first ca ->linked_slot en msg 152 ->
creation_nonce_words en o ev rec msg ->
qbb o ev rec en ->evaluate(gc_body,en)=(r,t) ->finish_or_error r ->
pointer_bank_at msg 32 en o ev rec t \/creation_launch_bank_at msg 32 en o t ev rec r.
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Nonce Init Run Flow.
pose proof Seed as(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & Lo & Hi & Aa & _).
assert(Sender:named_sender en ev bs tx msg fence first).
{ exists pl,rows,n,bo,arr,log,builder,sp;do 10 (split;[assumption|]);exact Aa. }
assert(Root:receipt_root en msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Idx)Floor). }
assert(Ready:forall w,reached gc_body en gc_rest1 w ->receipt_entry msg a w ev).
{ intros w At;exact(proj2(receipt_from_sender input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached gc_body en branch h ->(branch=gc_col \/branch=gc_rest2) ->
exists child,contract_for h child msg).
{ intros branch h At Kind;refine(receipt_nonce_path msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(receipt_warmed_index msg a w s ev (path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
refine(creation_recipient_launch msg input ctxt s0 k lower a u en o t ev rec r D U P Site R Body Low M Fr Gap
(receipt_root_low en msg Root) _ _ Init Run Flow).
2:{ intros h At;exact(Nonce gc_rest2 h _ (or_intror(conj eq_refl eq_refl)) At (Contract _ _ At (or_intror eq_refl))). }
split;[|split].
- intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
exact(creation_sender_word input ctxt s0 k lower a u en o ev rec bs tx msg fence first site args D U P Site R Body Low M Gap Sender Here).
- intros h At site f args Name Here;unfold create_inc in Name;apply bool_decide_spec in Name;subst f.
exact(Nonce gc_col h gc_col (or_introl(conj eq_refl eq_refl)) At (Contract _ _ At (or_introl eq_refl)) site args Here).
- intros w At site f args Name Here.
pose proof(path_mapped _ _ _ _ M At)as Mw.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rw.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
+ apply bool_decide_spec in W;subst f.
exact(creation_warm_word a w o ev rec site args msg Mw Gap (Ready w At)Here).
+ apply bool_decide_spec in A;subst f.
exact(creation_alive_word msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap (Ready w At)Here).
+ apply bool_decide_spec in B;subst f.
exact(creation_deploy_word msg input ctxt s0 k lower a u w o ev rec site args D U P Site Rw Body Low Mw Fr Gap (Ready w At)Here).
Qed.
End Qz2fe7.

Module Qz2fe8.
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
Import HostMemory.
Import extra.
Import Qz2f9 Qz232b Qz22b1 Qz242d Qz1a59 Qzdb Qz3 Qz1cad Qz2ee9 Qz2eea Qz2f4e Qz2f64 Qz1f27 Qz1bf Qz46 Qze5 Qz1f28 Qz1f2a Qz17 Qz946 Qz944 Qz2ff Qz60f Qz7e Qz2f88 Qz2fe7 Qz1a3 Qz5 Qz67b Qz1181 Qz100d Qz1d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_nonce_frames input ctxt s0 k lower (a u en o:S) ev rec msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_nonce_words en o ev rec msg.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At (child & Packet)
site args Here x p ls rt r z Route (Bank & Slot) Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(lreach_reached _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached frame_dispatch_call a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rh Reach)
(call_site_child x site _ args p ls rt Here Enter)).
- exact(proj2(cut_invocation_anchor a u h x z sc_mark gc_rest2 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit & L).
pose proof Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
destruct(nonce_site h x child hit site args Mh Act L Here)as(Gas & Names & ->).
all: destruct(contract_gas_for h x child msg Packet Gas Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender &
Owner & Active & Tables & Sender & Key & J & Floor & _);
destruct Enter as(vs & Args & Lookup & _);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->);
cbn[Qz232b.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qz242d.readable_key bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(created_key_keep x c _ _ _ _ _ _ (Qz1a59.preserve_reservations_frame x c _ _ _ _ _ eq_refl)Created));
split.
all: try solve[refine(nonce_light input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _ (qbb_data o x c ev rec eq_refl Bank));
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender;
exact(conj Tc(conj Addr(conj Kc(conj J Floor))))].
all: rewrite <-Slot;unfold gas_cell;
refine(proj1(indexed_nonce_words input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Mx Tc Addr Kc J Floor Body Time) _ _);
destruct(proj1 Tables)as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit & _);
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qz2fe8.

Module Qz2fe9.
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
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import Qz2324 Qz235d Qz22b1 Qzdb Qz1 Qz1cad Qz2f73 Qz1cae Qz1f27 Qz17c2 Qz1bf Qze5 Qz1c39 Qz45b Qz1ca6 Qz45f Qz1f25 Qz1f28 Qz17 Qz90 Qz2ff Qz60f Qz7e Qz50 Qz2fe8 Qz2fe7 Qz2fca Qz2fc5 Qz2e67 Qz1a3 Qz5 Qz1d Qz1b14 Qz2f3f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Definition receipt_child_exit d (e t:S) ev rec msg (r:option(result 64)):=
exists en h z w last v mid,
reached(creation_handler d)e gc_body en /\reached gc_body en gc_rest2 h /\
qbb e ev rec h /\state_frame t=state_frame z /\evaluate(gc_rest2,h)=(mid,z) /\
reached gc_rest2 h sc_call w /\pointer_bank_at msg 32 e e ev rec w /\
evaluate(sc_call,w)=(v,last) /\state_frame t=state_frame last /\
((v=None /\mid=Some(panSem.Return(ValWord(n2w 1))) /\exists val,r=Some(panSem.Return val)) \/
(v=r /\mid=r /\exists err,r=Some(Exception(strlit "EvmErr")err))).

Theorem creation_op_recipient input ctxt s0 k lower (a u e t:S) d ev rec r bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->w2n(msg+n2w 32)%w+8<=scratchStart ->
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->launch_cell e ev rec msg 32 pre) ->
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152) ->
evaluate(creation_handler d,e)=(r,t) ->finish_or_error r ->
gas_cell t msg 32=gas_cell e msg 32 \/receipt_child_exit d e t ev rec msg r.
Proof.
intros D start U P Site Handler Body Low Me Fe Gap Below Setup Sender Run Flow.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(creation_run e t d r Me Shape Run)as[(ex & Early)|(pre & caller & ls & rt & mid & Pre & Data & Path & Enter & At & Outcome)].
{ left;exact(proj2(Setup t _ Early eq_refl)). }
set(en:=set_locals ls(dec_clock caller))in *.
destruct(Setup pre None Pre Logic.I)as((Banks & Buffer & _) & Saved).
assert(Q:qbb e ev rec en)by exact(qbb_data e pre en ev rec (eq_sym Data)(conj Banks Buffer)).
assert(Msg:gas_cell en msg 32=gas_cell e msg 32).
{ unfold gas_cell;rewrite <-(f_equal fst Data:memory pre=memory en);exact Saved. }
destruct(Sender en At)as(Seed & ca & Arg & Key & Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
pose proof(fun result=>indexed_creation_launch input ctxt s0 k lower a u en e mid ev rec result bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link
(creation_nonce_frames input ctxt s0 k lower a u en e ev rec msg D U P Site Rh Body Low Men Fe Gap) Q)as Step.
destruct Outcome as[(err & -> & Throw & Back)|(val & w & Call & Tail & Back)].
- destruct(Step _ Throw eq_refl)as[(_ & Ptr)|(h & z & v & last & res & Visit & Hbank & Zframe & Rest & Reach & (Bw & Ptr) & Test & Exit & Cases)].
+ left;unfold gas_cell;rewrite(f_equal memory Back:memory t=memory mid);exact(eq_trans Ptr Msg).
+ right;exists en,h,z,v,last,res,(Some(Exception(strlit "EvmErr")err)).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Back Zframe)(conj Rest(conj Reach
(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Back Exit)_))))))))).
destruct Cases as[(_ & Bad)|(E & _)];[discriminate Bad|right;split;[exact E|split;[reflexivity|exists err;reflexivity]]].
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in *.
assert(F:state_frame post=state_frame mid)by exact(Qz1cae.frame_set_var mid _ val _).
destruct(Step _ Call Logic.I)as[(B & Ptr)|(h & z & v & last & res & Visit & Hbank & Zframe & Rest & Reach & (Bw & Ptr) & Test & Exit & Cases)].
+ left;pose proof(qbb_frame e mid post ev rec F B)as(Bp & Pp).
assert(Mp:mapped post)by exact(mapped_preserved _ _ _ _ Call Men).
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
destruct(below_slot post ev rec _ Fe Gap(proj1 Bp)Below)as(Cls & _ & Words & Apart & _).
unfold gas_cell;rewrite(f_equal memory Back:memory t=memory w).
rewrite(stack_phrase_kept _ post w ev rec 1 _ _ started_tail_checked Mp Fe Gap Words Apart Cls Tail Go).
rewrite(f_equal memory F:memory post=memory mid);exact(eq_trans Ptr Msg).
+ destruct Cases as[(-> & Eq)|(_ & err & Bad)];[|discriminate Bad].
injection Eq as E;subst val.
assert(Hs:has_word post(strlit "started")(n2w 1))
by(unfold has_word,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(started_tail_return post w _ Hs Tail)as(ret & ->).
assert(Final:state_frame t=state_frame mid).
{ rewrite Back,(Qz1c39.started_skip post w ret Hs Tail);exact F. }
right;exists en,h,z,v,last,None,(Some(panSem.Return(ValWord(n2w 1)))).
refine(conj At(conj Visit(conj Hbank(conj(eq_trans Final Zframe)(conj Rest(conj Reach
(conj(conj Bw(eq_trans Ptr Msg))(conj Test(conj(eq_trans Final Exit)_))))))))).
left;split;[reflexivity|split;[reflexivity|exists ret;reflexivity]].
Qed.
End Qz2fe9.

Module Qz2fea.
Import SourceSemantics Parameters SourceAllocation.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz22b1 Qz240a Qz198 Qzdb Qz3 Qz1 Qz2ef3 Qz2ef4 Qz1f27 Qz436 Qz1bf Qze5 Qz22 Qz1f25 Qz1f28 Qz17 Qz944 Qz25b Qz2ff Qz60f Qz7e Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz1d.
Import Qz2f87 Qz2ef5 Qz67b Qz46.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma prelude_recipient msg input ctxt s0 k lower (a u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a child_prelude s ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped s ->
indexed_start_for s msg ->has_word s(strlit "kind")(n2w 2) ->
(forall m,has_word s(strlit "cm")m ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m)) ->
evaluate(child_prelude,s)=(None,z) ->gas_cell z msg 32=gas_cell s msg 32.
Proof.
intros D start U P Root Rd Body Cut M
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & m & ca & T & J & Floor & Cm & Cell & K) Kind Sp Pre.
pose proof(proj1(prelude_rows_words bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Rd Body Cut M T J Floor Cm Cell K Kind (Sp m Cm) Pre))as Words.
pose proof(proj1 T)as(hp & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit & Bound & _).
pose proof(w2n_lt hp);unfold gas_cell;apply Words;unfold contained_word;rewrite frame_slot_offset by lia;lia.
Qed.

Lemma creation_throw_recipient msg input ctxt s0 k lower (a u w last:S) ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped w ->
launch_for w msg ->evaluate(sc_call,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
gas_cell last msg 32=gas_cell w msg 32.
Proof.
intros D start U P Root Rd Body Cut Mw
(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & m & ca & sender & sp & fp &
T & J & Floor & Cm & Cell & K & _ & _ & _ & _ & _ & Sp & _) Run.
assert(Seed:indexed_start_for w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(indexed_exception_for msg w last ex(proj1 Mw)Seed Run)as(s & z & (Ready & Kind & Name) & At & Frame & Pre & Data).
assert(Sp0:forall x,has_word s(strlit "cm")x ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord x)).
{ intros x H;unfold has_word in H;rewrite Name,Cm in H;injection H as <-.
rewrite(f_equal globals Frame:globals s=globals w);exact Sp. }
pose proof(prelude_recipient msg input ctxt s0 k lower a u s z D U P Root (reached_trans _ _ _ _ _ _ Rd At)
Body Cut (path_mapped _ _ _ _ Mw At) Ready Kind Sp0 Pre)as Saved.
unfold gas_cell in Saved|-*;rewrite(f_equal fst Data:memory last=memory z),Saved,(f_equal memory Frame:memory s=memory w);reflexivity.
Qed.
End Qz2fea.

Module Qz2feb.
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
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import Qz2324 Qz22b1 Qzdb Qz3 Qz1 Qz1cad Qz1caf Qz2f73 Qz1f27 Qz2df Qz13ce Qz17c2 Qz1bf Qze5 Qz473 Qz22 Qz45f Qz1f25 Qz17 Qz90 Qz2ff Qz60f Qz10 Qz7e Qz50 Qz51 Qz2fe1 Qz2fd1 Qz2fe9 Qz2fcf Qz2fea Qz2fca Qz2fc5 Qz2e67 Qz1919 Qz1a3 Qz5 Qz1d Qzc Qzed0 Qz2f3f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque guest_table guestAst evaluate dispatcher.

Definition normal_creation_recipient d (e t:S) ev rec msg:=
exists h z w last,reached(creation_handler d)e gc_rest2 h /\qbb e ev rec h /\state_frame t=state_frame z /\
evaluate(gc_rest2,h)=(Some(panSem.Return(ValWord(n2w 1))),z) /\reached gc_rest2 h sc_call w /\
pointer_bank_at msg 32 e e ev rec w /\evaluate(sc_call,w)=(None,last) /\state_frame t=state_frame last.

Lemma creation_dispatch_recipient input ctxt s0 k lower (a u:S) op ev rec bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=240 \/op=245) ->eval a frame_opcode_fetch=Some(ValWord(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->
w2n(msg+n2w 32)%w+8<=scratchStart ->
(forall (d:bool) e,op=(if d then 245 else 240) ->reached frame_dispatch_call a(creation_handler d)e ->
state_frame e=state_frame a ->creation_pointer_context d e ev rec /\
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->launch_cell e ev rec msg 32 pre) /\
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152) /\
(normal_creation_recipient d e u ev rec msg ->gas_cell u msg 32=gas_cell a msg 32)) ->
gas_cell u msg 32=gas_cell a msg 32.
Proof.
intros D start U P Root Call Low Op Fetch Fe Gap Sx Below Ready.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:function_body(opcode_decl op)=creation_handler d)by(rewrite Kind;destruct d;reflexivity).
pose proof(reached_dispatch_entry frame_dispatch_call a a u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:has_word(dispatch_entry a(n2w op))(strlit "op")(n2w op)).
{ unfold has_word,dispatch_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:panSem.code(dispatch_entry a(n2w op))=guest_table)by exact(proj1 M).
destruct(below_slot a ev rec _ Fe Gap Sx Below)as(_ & Hand & _).
destruct(source_work_total statement_steps frame_dispatch_call a)as(kk & W).
destruct(frame_call_execution a u (n2w op) kk(proj1 M)Fetch Call W)
as(z & j & J & [(rv & Run & -> & _)|(exn & hnd & Run & Handler & H & _)]).
- destruct(create_handler_return _ a _ z op rv Op Cen Hop DL Run)as(h & t' & value & AtH & En & HRun & HEnd).
rewrite Decl in AtH,HRun.
destruct(Ready d h Kind AtH En)as(_ & Setup & Sender & Normal).
assert(Back:state_frame(set_locals(locals a)z)=state_frame t')by exact HEnd.
destruct(creation_op_recipient input ctxt s0 k lower a _ h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH) Fe Gap Below Setup Sender HRun Logic.I)
as[Eq|(en & b & y & w & last & v & mid & Path & At & Bh & Ez & Hit & Bw & Start & Test & End & Cases)].
+ unfold gas_cell in Eq|-*;rewrite(f_equal (@memory 64 _)Back:memory(set_locals(locals a)z)=memory t'),Eq,
(f_equal (@memory 64 _)En:memory h=memory a);reflexivity.
+ destruct Cases as[(-> & -> & _)|(_ & _ & err & Bad)];[|discriminate Bad].
apply Normal;exists b,y,w,last.
exact(conj(reached_trans _ _ _ _ _ _ Path At)(conj Bh(conj(eq_trans Back Ez)(conj Hit(conj Bw(conj Start(conj Test(eq_trans Back End)))))))).
- destruct(create_handler_exception _ a _ z op exn Op Cen Hop DL Run)as(h & t' & AtH & En & HRun & HEnd).
rewrite Decl in AtH,HRun.
destruct(creation_op_parent input ctxt s0 k lower a u h t' d ev rec _ D U P Root AtH Call Low
(path_mapped _ _ _ _ M AtH) Fe Gap (proj1(Ready d h Kind AtH En)) HRun eq_refl)
as[(((St & _) & _) & _)|((v & Bad) & _)];[|discriminate Bad].
destruct(Ready d h Kind AtH En)as(_ & Setup & Sender & _).
pose proof(path_mapped _ _ _ _ M AtH)as Mh.
assert(Slot:gas_cell z msg 32=gas_cell a msg 32).
{ change(gas_cell(state_frame z)msg 32=gas_cell(state_frame a)msg 32);change(state_frame h=state_frame a)in En;rewrite HEnd,<-En.
destruct(creation_op_recipient input ctxt s0 k lower a u h t' d ev rec _ bs tx msg fence first D U P Root AtH Call Low
Mh Fe Gap Below Setup Sender HRun eq_refl)
as[Eq|(en & b & y & w & last & v & mid & Path & At & Bh & Ez & Hit & Bw & (Bank & Saved) & Test & End & Cases)].
- exact Eq.
- destruct Cases as[(_ & _ & val & Bad)|(-> & -> & _)];[discriminate Bad|].
destruct(Sender en Path)as(Seed & ca & Arg & Key & Link).
pose proof(reached_trans _ _ _ _ _ _ AtH Path)as R.
pose proof(reached_trans _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ R At) Bw)as Visit.
pose proof(receipt_child_launch input ctxt s0 k lower a u en b w y ev rec _ bs tx msg fence first ca
D U P Root R Call Low (path_mapped _ _ _ _ Mh Path) Gap Seed Arg Key Link At (proj1(proj1 Bh)) Bw Hit
(or_intror(ex_intro _ exn eq_refl)))as Rows.
rewrite End;exact(eq_trans(creation_throw_recipient msg input ctxt s0 k lower a u w last exn
D U P Root Visit Call Low (path_mapped _ _ _ _ M Visit) Rows Test)Saved). }
assert(MGz:memory_globals z=memory_globals t')by exact(f_equal(@memory_globals HostMemory.HostMemory)HEnd).
pose proof(executing_stack_data t' z ev rec MGz St)as Sz.
pose proof(mapped_preserved _ (dispatch_entry a(n2w op)) _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught u exn(proj1 Mz)eq_refl Handler)as(err & ls & last & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof Sz as((Ev & Cur & Empty & _) & _ & _).
destruct(exception_frame_keys entry last ev rec err v nil eq_refl Mz Empty Ev Cur Fe Gap Arg Body)as(_ & Words).
unfold gas_cell;rewrite(f_equal(@memory 64 _)End:memory u=memory last),(Words _ Hand);exact Slot.
Qed.
End Qz2feb.

Module Qz2fec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2083 BBCopy Qz50 Qz1f55 Qzdb Qz13ce Qz1bf Qz250 Qz1c5 Qz1c6 Qze5 Qz1c2 Qz7f Qzd8a Qz113c Qz22 Qz31c Qz1207 Qz13c1 Qzf43 Qzf Qz17 Qz946 Qz2a3 Qz457 Qz2ff Qz60f Qz10 Qz7e Qz1a3 Qz5 Qz1fce Qz1d Qzc Qz5f.
Import Qz2fd0 Qz2fd2 Qz2fcf Qz2f7b Qz2f87 Qz2f88 Qz2f66 Qz1f27 Qz2eee Qz2fd6 Qz2fd7 Qz2fda Qz2f3f Qz1f25.
Import Qz1ace Qzf0a Qzd91 Qz436 Qz1192 Qz242d Qz2fe0 Qz2feb Qz2e67 Qz2f5e Qzd6c Qz17c2 Qz162.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

Import HostMemory.

Lemma payment_creation_recipient input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
bb_aw_head start lower ->all_creation103 start lower ->
forall head x y j,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->lower<=clock y ->
banked_buffer_head start x ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
forall pc u(op:word 8),let a:=frame_call_state(before_selection(dec_clock x))pc in
after_short_cases(dec_clock x)y j ->~cleanup_step(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 ->
~(List.In(w2n op)[55;57;62;94;82;83] /\copy_ready(dec_clock x)) ->w2n op<>32 ->
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
(w2n op=240 \/w2n op=245) ->
forall ev rec,executing_stack_state a ev rec ->placed_frame_buffer a ev ->frame_record ev ->
w2n rec+104<=w2n ev ->guest_arenas a ->
forall bs pl rows n bo arr tx log builder msg fence first,
active_warm_driver bs pl rows n bo arr tx log builder msg fence first a ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->child_message_links a ev msg ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->gas_cell u msg 32=gas_cell a msg 32.
Proof.
intros D start U P AWH Src
head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena
bs pl rows n bo arr tx log builder msg fence first Active Ix Target Links Journal Floor.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).

pose proof(creation_handler_facts input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bx W pc u op
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
destruct(Src head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)
as(b0 & p0 & r0 & n0 & o0 & a0 & t0 & l0 & g0 & m0 & f0 & i0 & Ix0 & _ & _ & _ & Fields & Rows).
pose proof(proj1 Ix0)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts0 & _).
pose proof(proj1 Ix)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
fold a in Ts0;rewrite Ts in Ts0;injection Ts0 as <-.
assert(Link:gas_cell a ev 168=gas_cell a msg 152).
{ rewrite !load_cell_word,(proj1 Links);reflexivity. }
pose proof(creation_active_slot a ev rec msg bs pl rows n bo arr tx log builder msg fence first Active Ex Link)as Init.
assert(Root:receipt_root a msg)by(exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1 Ix) Floor)).
refine(creation_dispatch_recipient input ctxt s0 k lower a u (w2n op) ev rec bs tx msg fence first D U P Site Body Low Lop Fa Fr Gap Ex
(receipt_root_low a msg Root) _).
intros d e Op Handler Ea.
destruct(Ready d e Op Handler (reached_trans _ _ _ _ _ _ Site Handler) Ea)as((_ & Tail) & Context & Both).
split;[exact Context|].
destruct(receipt_handler_sender input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows d e Handler Ea)as(Setup & Sender).
split;[exact Setup|split;[exact Sender|]].
intros(h & last & w & mid & AtH & Ih & Final & Rlast & Sc & (Iw & Slot) & Call & End).
assert(Mem:memory e=memory a)by exact(f_equal (@memory 64 _)Ea).
assert(Rebase:forall t,qbb e ev rec t ->qbb a ev rec t).
{ intros t ((St & Obs) & Buf);split;[split;[exact St|]|exact Buf].
intros addr H;now rewrite(Obs addr H),Mem. }
assert(Ptr:gas_cell e msg 32=gas_cell a msg 32)by(unfold gas_cell;now rewrite Mem).
pose proof(reached_trans _ _ _ _ _ _ Handler AtH)as Reach.
destruct(Both h AtH(ex_intro _ ev(ex_intro _ rec(proj1(proj1 Ih))))w last _ Sc Rlast)as(Index & b & Rb & Fb).
assert(Row:forall anchor,receipt_contract_site a u anchor ->launch_for w anchor).
{ intros anchor Seed.
pose proof(Seed d e h ev rec w last Handler Ea AtH (Rebase _ Ih) Sc Rlast Final)as Contract.
exact(normal_contract_for anchor input ctxt s0 k lower a u h w last ev rec _
D U P Site Reach Body Low Contract (proj1(proj1 Ih)) Sc Rlast). }
assert(Contract:receipt_contract_site a u msg).
{ exact(receipt_handler_contract input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Rows). }
assert(Start:returned_start_at false (Some msg) a u ev rec).
{ exists w,mid;split.
{ intros other Eq;injection Eq as <-;exact(conj(Row msg Contract)(eq_trans Slot Ptr)). }
split;[intro Bad;discriminate Bad|].
refine(conj (reached_trans _ _ _ _ _ _ Reach Sc)(conj (Rebase _ Iw)(conj (proj2(Tail h AtH) w Sc)(conj Index(conj Row(conj _(conj Call End))))))).
exists b;exact(conj(reached_trans _ _ _ _ _ _ Reach Rb)Fb). }
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(returned_open_at false (Some msg) input ctxt s0 k lower a u ev rec D U P Site Body Low Fr Gap Start)as Open.
pose proof(resume_creation_at false (Some msg) a u ev rec Ma Fr Gap Open)as Resume.
exact(proj1(proj2(creation_publication_layout false (Some msg) input ctxt s0 k lower a u ev rec D Site Ma Fr Gap U P Low Body Resume))msg eq_refl).
Qed.
End Qz2fec.

Module Qz2fed.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qz2252 Qzd59 Qz3 Qz2f5 Qz13ce Qz1cb4 Qz17 Qz60f Qz62f Qz7e Qz51 Qz5 Qz1d6a Qz1d Qz5f.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Definition optional_account_entry(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "get_account_optional")|_=>false end.

Lemma paid_lookup_arenas (start s:S) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->lower<=clock s ->guest_arenas s.
Proof.
intros M B U P Site Time.
refine(paired_source_arena optional_account_entry start s (function_body guestFn_get_account) lower
_ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros;reflexivity.
Qed.

Lemma paid_setup_journal {F} op(h pre:state 64 F):
(op=241 \/op=242) ->mapped h ->evaluate(funds_setup op,h)=(None,pre) ->
FLOOKUP(globals pre)(strlit "journal")=FLOOKUP(globals h)(strlit "journal").
Proof.
intros Op M Run.
refine(run_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) (funds_setup op,h) (proj1 M) _ _ _ Run).
destruct Op as[->| ->];vm_compute;reflexivity.
Qed.

Local Opaque evaluate guestAst guest_table.

Lemma paid_lookup_cursor (s t pre:S) ev rec rv:
mapped s ->guest_arenas s ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->
memory_globals pre=memory_globals t ->executing_stack_state pre ev rec ->w2n rec+104<=w2n ev ->
exists sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n ev.
Proof.
intros M (hp & fp & sp & (_ & _ & Sp) & _) Run Data Ex Gap.
destruct(executing_scratch_ptr pre ev rec Ex)as(p0 & Ptr & _ & Cap).
rewrite(f_equal snd Data:globals pre=globals t)in Ptr.
pose proof(get_account_returns_scratch s t sp rv M Sp Run)as Eq.
change(FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp))in Eq.
rewrite Eq in Ptr;injection Ptr as <-.
exists sp;split;[exact Sp|lia].
Qed.
End Qz2fed.

Module Qz2fee.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qz464 Qz2252 Qz2257 Qzd95 Qz3 Qz1ddc Qz1f2a Qz191 Qz17 Qz946 Qz392 Qz2ff Qz31f Qz7e Qz51 Qz5 Qz1a2.
Open Scope N_scope.
Import ListNotations.

Lemma sender_suffix_shape op:(op=241 \/op=242) ->
exists sh args tail,prefix_target sender_site [] (funds_setup op)=
Some(DecCall(strlit "sender")sh(strlit "get_account")args tail) /\
arithmetic_read_only(arithmetic_reader 12)tail=true.
Proof.
intros[->| ->];match goal with |- context[prefix_target sender_site nil (funds_setup ?op)] =>
let t:=eval vm_compute in (prefix_target sender_site nil (funds_setup op)) in
lazymatch t with Some (DecCall _ ?sh _ ?args ?tail) =>exists sh,args,tail;split;vm_compute;reflexivity end end.
Qed.
Local Opaque evaluate guestAst guest_table.

Lemma paid_sender_exit {F} op(h pre:state 64 F):
(op=241 \/op=242) ->mapped h ->evaluate(funds_setup op,h)=(None,pre) ->
exists site x args ls rt rv z,
reached(funds_setup op)h site x /\sender_site site=true /\calls_here site(strlit "get_account")args /\
Qz7e.entry_call x(strlit "get_account")args(function_body guestFn_get_account)ls rt /\
evaluate(function_body guestFn_get_account,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) /\
memory_globals pre=memory_globals z /\memaddrs pre=memaddrs z /\be pre=be z /\clock pre<=clock z.
Proof.
intros Op M Run.
destruct(sender_suffix_shape op Op)as(sh & args & tail & Target & Read).
destruct(normal_prefix_path _ _ _ _ Target _ _ _ _ (reached_root _ h) Run)as(x & last & Path & At & _ & Whole).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Whole)as(fin & Back & Frame).
rewrite Run in Back;injection Back as <-.
destruct(normally_returned_binding _ _ _ _ _ _ _ Whole)as(b & ls & rt & rv & z & next & Entry & Call & Edge & Tail & Exit).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Entry as(vs & _ & Lookup & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Lookup)as ->.
pose proof(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ At Edge))as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Read _ _ _ (proj1 Mt) Tail)as Data.
destruct(evaluate_invariants _ _ _ _ Tail)as(D & _ & B & _).
pose proof(reached_child _ _ _ _ _ _ At(call_site_child x (DecCall(strlit "sender")sh(strlit "get_account")args tail) (strlit "get_account") args _ ls rt (conj eq_refl eq_refl) Entry))as Hit.
exists (DecCall(strlit "sender")sh(strlit "get_account")args tail),x,args,ls,rt,rv,z;refine(conj At(conj eq_refl(conj(conj eq_refl eq_refl)(conj Entry(conj Call _))))).
subst last.
refine(conj(eq_trans(f_equal (@memory_globals F) Frame)Data)(conj(eq_trans(f_equal (@memaddrs 64 F)Frame)D)
(conj(eq_trans(f_equal (@be 64 F)Frame)B)_))).
exact(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Call).
Qed.
End Qz2fee.

Module Qz2fef.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import Qz1cb5 Qz242d Qz3 Qz1 Qz2f15 Qz436 Qze5 Qz1192 Qzdfe Qz2f32 Qz2f0f Qz2ee1 Qz60f Qz7e Qz5 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem paid_sender_lookup input ctxt s0 k lower (s t:S) ev bs pl rows n bo arr tx log builder msg fence first addr ret sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_get_account)s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
frame_record ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
w2n sponge_frontier<=w2n bs ->has_word s(strlit "addr")addr ->readable_key bs tx msg fence first s addr ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->
sender_pass s t ev bs tx msg fence first /\lookup_indexes t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Site U P Run Time Fr Sp Cap Floor Arg Key Ix Order.
assert(Phase:readable_phase true s tx addr).
{ destruct(readable_key_reads bs tx msg fence first s addr Key (proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(key_facts_of_lookup s bs tx addr (proj2(proj2 Ix))(band_lookup_key s bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }

assert(High:forall q,w2n ev+280<=w2n q ->memory t q=memory s q).
{ intros q H;destruct Fr as(Lo & _);change(scratchStart<=w2n ev)in Lo.
exact(readable_account_high input ctxt s0 k s t ret q sp lower bs pl rows n bo arr tx log builder msg fence first
D Site (proj1 Ix) addr Phase Arg Sp ltac:(lia) ltac:(lia) U P Run Time). }
destruct(creator_getter_cells input ctxt s0 k s t addr lower bs pl rows n bo arr tx log builder msg fence first ret
D Site U P Ix Arg Key Floor Order Run Time)as(Move & Post & Cells & _).
refine(conj(conj(conj (Cells 32 ltac:(lia)) High)_)Post).
intros owns R;exists owns;exact(conj(Move owns R)(fun _ _ X=>X)).
Qed.
End Qz2fef.

Module Qz2ff0.
Import Qz2fc9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz464 Qz2252 Qz1ca3 Qz1bbd Qzdb Qz3 Qz46 Qze5 Qz2bf Qz473 Qz1ca7 Qz1ca5 Qz45f Qz1c9a Qz1f26 Qz2ed6 Qz1f24 Qz1c15 Qz17 Qz971 Qzed6 Qz2ff Qz48b Qz31f Qz7e Qz461 Qz2fc5 Qz5 Qz1d Qz1a2.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Definition paid_bound op:=if (op=?241)%N then call_bnd else cc_bnd.

Lemma paid_prefix_target_at base off (start e y o:state 64 HostMemory.HostMemory) op ev rec r:
(op=241 \/op=242) ->
panSem.code start=guest_table ->reached Qz1d.entry_call start(function_body(opcode_decl op))e ->mapped e ->
frame_record ev ->w2n rec+104<=w2n ev ->launch_location ev base off ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->calls_here site f args ->
preserves_invocation(funds_setup op)e(launch_cell o ev rec base off)site f args) ->
launch_cell o ev rec base off e ->evaluate(funds_setup op,e)=(r,y) ->launch_flow r ->
launch_cell o ev rec base off y.
Proof.
intros Op Cs Root M Fe Gap Loc Writers Ie Run Flow.
assert(Check:checked_extra_effects launch_store(effect_function(paid_bound op)5)(funds_setup op)=true)
by(destruct Op as[->| ->];[exact call_prefix_checked|exact cc_prefix_checked]).
refine(marked_prefix_target_at base off start e y o _ ev rec r funds_mark _ Check Cs Root M Fe Gap Loc _ _ Ie Run Flow).
{ intros site f args _ W;exact(Writers site f args(or_introl W)). }
intros site f args B FalseBase Here.
assert(Extra:f=strlit "u256_is_zero" \/f=strlit "u256_lt" \/f=strlit "get_account" \/
op=241 /\(f=strlit "is_account_alive" \/f=strlit "charge_state_gas")).
{ destruct Op as[->| ->];change(call_bnd f=true)in B || change(cc_bnd f=true)in B;
unfold call_bnd,cc_bnd in B;rewrite FalseBase in B;repeat rewrite Bool.orb_true_iff in B;
repeat rewrite bool_decide_spec in B;intuition congruence. }
destruct Extra as[->|[->|[->|[Op1 [->| ->]]]]].
-
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e (launch_cell o ev rec base off)(strlit "u256_is_zero")Az _ M site args Here).
intros x z E _ _ (H & Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact Slot].
-
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
refine(reader_invocation _ e (launch_cell o ev rec base off)(strlit "u256_lt")Al _ M site args Here).
intros x z E _ _ (H & Slot);split;[exact(rjbL_data o x z ev rec E H)|unfold gas_cell;rewrite(f_equal fst E:memory z=memory x);exact Slot].

- exact(Writers site _ args(or_intror(or_introl eq_refl))ltac:(discriminate) Here).
- exact(Writers site _ args(or_intror(or_intror(conj Op1 eq_refl)))ltac:(discriminate) Here).
- intros x p ls rt r0 z At (Ix & Slot) Enter Body Fl.
split;[exact(charge_inv_light _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Qz1ca7.charge_lookup Look)as ->.
rewrite <-Slot;unfold gas_cell.
apply(slot3_body_keep (set_locals ls(dec_clock x))z ev _ state_charge_leaves r0(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Body).
intros i I;apply(launch_refund_apart ev base off i Fe Loc);cbn in I;intuition lia.
Qed.
End Qz2ff0.

Module Qz2ff1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2252 Qz242d Qz2257 Qz1ca3 Qzf0a Qzdb Qz3 Qz13ce Qz1bf Qze5 Qz2bf Qzd8a Qz473 Qz113c Qz45f Qz2edb Qz2ed6 Qz1f24 Qz17 Qz971 Qz2f08 Qz2fb3 Qz2f26 Qz2f28 Qz2f3c Qz2fb4 Qz2f0f Qz60f Qz31f Qz7e Qz461 Qz50 Qz51 Qz2fb1 Qz2ff0 Qz1a3 Qzd6c Qz5 Qz1d Qz1197 Qz1ad2 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qz2fc5 Qz2f23 Qz45b.
Definition funds_word {F}(e:state 64 F) op ev rec base off site f args:=
forall x p ls rt r z,reached(funds_setup op)e site x ->rjbL e ev rec x ->
Qz7e.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
gas_cell z base off=gas_cell x base off.

Lemma above_funds (e o:S) op ev rec base off site f args:
frame_record ev ->
((base=ev /\off=112) \/(o=e /\funds_word e op ev rec base off site f args)) ->
above_launch(funds_setup op)e o ev rec site f args ->
preserves_invocation(funds_setup op)e(launch_cell o ev rec base off)site f args.
Proof.
intros Fr [(-> & ->)|(-> & WordKeep)] W.
- exact(above_target _ _ _ _ _ _ _ _ Fr W).
- intros x p ls rt r z At (Ix & Slot) Enter Body Fl.
exact(conj(proj1(W x p ls rt r z At Ix Enter Body Fl))
(eq_trans(WordKeep x p ls rt r z At Ix Enter Body Fl)Slot)).
Qed.

Lemma paid_target_writers (o:S) base off input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->calls_here site f args ->
((base=ev /\off=112) \/(o=e /\funds_word e op ev rec base off site f args)) ->
preserves_invocation(funds_setup op)e(launch_cell o ev rec base off)site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here Mode.
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ apply above_funds;[exact Fr|exact Mode|]. exact(warm_above_anch input ctxt s0 k lower a u e o ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>paid_warm_seeds input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ apply above_funds;[exact Fr|exact Mode|]. exact(readable_above_anch input ctxt s0 k lower a u e o ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec (sender_site site) true with
|left Yes=>
let Facts:=paid_handler_pass input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
sender_readable_runtime op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))) R Yes Here En (proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep & Reg);
exact(runtime_readable_sender op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a z addr Reg Key))))
|right No=>readable_rt_old _ (paid_nested_seed input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here (proj1(Bool.not_true_iff_false _)No) z p ls rt R En)
end)). }

destruct Wm as[Wm|[Ga|[Op1 Al]]].
- destruct Mode as[(-> & ->)|(-> & WordKeep)].
+ exact(paid_handler_target o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
+ intros x p ls rt r z At (Ix & Slot) Enter Run Fl.
exact(conj(paid_handler_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here x p ls rt r z At Ix Enter Run Fl)
(eq_trans(WordKeep x p ls rt r z At Ix Enter Run Fl)Slot)).
- contradiction.
- subst op f;apply above_funds;[exact Fr|exact Mode|].
exact(paid_alive_above o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.

Lemma paid_setup_at base off input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
evaluate(funds_setup op,e)=(r,pre) ->launch_flow r ->
launch_location ev base off ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->calls_here site f args ->
(base=ev /\off=112) \/funds_word e op ev rec base off site f args) ->
rjbL e ev rec pre /\gas_cell pre base off=gas_cell a base off.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow Loc Words.
assert(Data:memory_globals e=memory_globals a)by exact(f_equal (@memory_globals HostMemory.HostMemory)Fe).
pose proof(executing_stack_data a e ev rec Data Ex)as Se.
pose proof(buffer_data_transfer a e ev Data Pb)as Be.
assert(Ae:guest_arenas e)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:launch_cell e ev rec base off e)by exact(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))eq_refl).
assert(Slot:gas_cell e base off=gas_cell a base off)by(unfold gas_cell;now rewrite(f_equal fst Data:memory e=memory a)).
rewrite <-Slot;unfold launch_cell in Ie;change(launch_cell e ev rec base off pre).
refine(paid_prefix_target_at base off start e pre e op ev rec r Op(evaluate_decls_functions _ guestAst s0 D)(reached_trans _ _ _ _ _ _ Site Rl)Me Fr Gap Loc _ Ie Run Flow).
intros site f args W Ne H.
refine(paid_target_writers e base off input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne H _).
destruct(Words site f args W Ne H)as[A|B];[left;exact A|right;exact(conj eq_refl B)].
Qed.

Lemma paid_setup_pointer input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
evaluate(funds_setup op,e)=(r,pre) ->launch_flow r ->
rjbL e ev rec pre /\gas_cell pre ev 112=gas_cell a ev 112.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow.
exact(paid_setup_at ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre r
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow
(or_introl(conj eq_refl eq_refl))(fun _ _ _ _ _ _=>or_introl(conj eq_refl eq_refl))).
Qed.
End Qz2ff1.

Module Qz2ff2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2252 Qz242d Qz1ca3 Qzf0a Qz3 Qz437 Qz13ce Qz1bf Qze5 Qzd8a Qz473 Qz113c Qz22 Qz1192 Qz2ed3 Qz2edb Qz1f2a Qz17 Qz2ff Qz2f08 Qz2f32 Qz2fed Qz2f3c Qz2f33 Qz2f0f Qz2fee Qz2fef Qz60f Qz7e Qz50 Qz2ff1 Qz1a3 Qzd6c Qz5 Qz1d Qz1ad2 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma paid_sender_result input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first pre:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
evaluate(funds_setup op,e)=(None,pre) ->
sender_pass a pre ev bs tx msg fence first /\
lookup_indexes pre bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log).
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix.
destruct(paid_sender_exit op e pre Op Me Prefix)as(site & x & args & ls & rt & rv & z & At & Yes & Here & En & Run & Data & Dom & Byte & _).
pose proof(paid_dispatch_read input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(paid_handler_pass input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Reg).
destruct(cut_invocation_anchor a u e x z funds_mark _ site _ args _ ls rt _ lower Rl Body Low At Here En Run)as(Lz & Rp).
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Hit.
assert(Ev:active_child e ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(sender_lookup_address op e x ev bs pl rows n bo arr tx log builder msg fence first site args _ ls rt
Op Me Fr Ev At Yes Here En Ix
(runtime_readable_sender op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a x addr Reg Key)))
as(addr & Key & Arg).
set(c:=set_locals ls(dec_clock x))in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(paid_lookup_arenas start c lower M (declaration_base _ _ _ D) U P Hit
(N.le_trans _ _ _ Lz(evaluate_clock _ _ _ _ Run)))as Ac.
destruct(paid_setup_pointer input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre None
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix Logic.I)as(((Stack & _) & _) & _).
destruct(paid_lookup_cursor c z pre ev rec rv (path_mapped _ _ _ _ M Hit) Ac Run Data Stack Gap)as(sp & Sp & Cap).
pose proof(pass_frame x c ev bs tx msg fence first eq_refl)as Enter.
pose proof(readable_key_regions bs tx msg fence first x c addr(proj2 Enter) Key)as Kc.
destruct(paid_sender_lookup input ctxt s0 k lower c z ev bs pl rows n bo arr tx log builder msg fence first addr rv sp
D Hit U P Run Lz Fr Sp Cap (proj1 Lay) Arg Kc (lookup_indexes_frame x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (proj1(proj2 Lay)))as(Pass & Tz).
split.
- exact(pass_trans a x pre ev bs tx msg fence first (conj Keep Reg)
(pass_trans x c pre ev bs tx msg fence first Enter
(pass_trans c z pre ev bs tx msg fence first Pass (data_pass z pre ev bs tx msg fence first Data Dom Byte)))).
- split;[exact(lookup_indexes_data z pre _ _ _ _ _ _ _ _ _ _ _ _ Tz Data Dom Byte)|].
rewrite(paid_setup_journal op e pre Op Me Prefix),(f_equal (@globals _ _) Fe:globals e=globals a);exact Log.
Qed.
End Qz2ff2.

Module Qz2ff3.
Import Qz1181 Qz1192.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2252 Qz242d Qzf0a Qz3 Qz13ce Qz436 Qz1bf Qze5 Qz473 Qz113c Qz22 Qz2edb Qz17 Qz2ff Qz2f0f Qz2ff2 Qz60f Qz7e Qz50 Qz2432 Qz1a3 Qzd6c Qz5 Qz1d Qz1ad2 Qz5f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma receipt_sender_tables input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre,evaluate(funds_setup op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
indexed_transfer_tables pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre,evaluate(funds_setup op,h)=(None,pre) ->lower<=clock pre ->
indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\readable_current_key h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(paid_sender_result input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site Rl Body Low Op (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))
Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)
as((Cells & Reg) & (R & _ & Reads) & Journal).
destruct(Fields e Rl Fe pre Prefix Time)as(b & p & r & n' & bo' & ar & tx' & lg & tag & m & f & j & R' & _ & Order & Linked).
assert(Tables:indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first).
{ pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct R' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts' & _).
rewrite Ts in Ts';injection Ts' as <-.
exact(conj R(conj Reads(conj Order Linked))). }
destruct(runtime_readable_sender 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Cells)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a pre addr Reg Key))
as(pm & addr & Ptr & Safe & Old & New & Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End Qz2ff3.

Module Qz2ff4.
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
Import Qzd6b Qzd77 Qzde9 Qz17 Qz2f5 ProtectedGlobal Qz2b7 Qz162 Qz4b Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz45b Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedb.
Import Qz464 Qzef5 Qzef4 PlacedSites Qzfc4 Qzfc5 Qzfc6 Qz4f8 Qz1a8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc7 Qz944 Qzfc9 Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb8 Qzfb9 Qzf9e.
Import Qzfcc SiteEm Qzfd1 Qz2f4.
Local Opaque guest_table guestAst evaluate dispatcher.
(* The HeapRes footprint for the store-free shared helpers alloc and heap_release: their whole call
   closure (with trap_with, whose only effect is a zero-length FFI call) contains no store, so every
   address is separate from their writes. *)
Definition stmark(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _|panLang.Store32 _ _=>true|_=>false end.
Definition sf_names:=map strlit["alloc";"heap_release";"trap_with"].
Definition sf(f:funname):bool:=memb f sf_names.
End Qz2ff4.

Module Qz2ff5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import Qz2f9 Qzd8a Qz7e Qz19d Qz5 Qz3 Qz1958 Qz1957 Qze5 Qz46 Qz2bf Qz17 ProtectedGlobal Qz2f5 Qz944 Qz945 Qz12c7 Qz464 Qz51 Qz12dd Qz65a Qz659 Qz1242 Qz13ac Qzee1 Qz16b2 Qz942 Qz352 Qz100d Qz31f Qz1a3 Qz461 Qz2b7 Qz123d Qz45b Qzdb Qz347.
Import panSem.
Import Qz1242 Qz1240 Qz93e.
Import Qzdff Qze00 Qz17b8 Qz466 Qz1d.
Import Qz1233 Qz195d Qzdf8.
Import Qz1733 Qz17b7 Qz17ba Qz17bb Qz17b9 Qz1959 Qz191f Qz461 Qz45f Qz45b Qzd8a Qz2b2 Qz1 Qz5 Qz3 Qz19d Qz2ff Qz17 Qz13e8 Qze5f Qzd57 Qz260 Qzdb Qz1bf ProtectedGlobal Qz1958 Qz1957 Qz31f Qzd6b Qzd62 Qz2bf Qzed4 Qzee1 Qz123d Qz2f0 Qz464 Qz162 Qz4b Qz183 Qz50 Qze5.
Import Qz195c Qz196c Qz196b Qz177c Qz39b Qz153 Qzd7e Qzdbc Qz843 Qz195f Qz196d Qz196e Qz1709 Qz1964 Qz7f.
Import Qz29f Qz191 Qz51 Qz1c27 Qz944 Qz2f4 Qz2f5 Qz942 Qz1247 Qz454 Qz12c7 Qz195b Qz7e.
Import Qz100d Qz1c2a Qz1a3 Qz1c28 Qz151 Qz44f Qz3e Qz1c29 Qz16dc.
Import lemmas.
Import Qz3 Qz5 Qz1 Qz90 Qz9df Qzd89 Qze5 Qzd8a Qzd8d Qz251 Qz2a3 Qz1c5 Qz7e Qz50.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9.
Import alignment.
Import alist.
Import Qz1d Qz3 Qz5 Qz17 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz9d3 Qz1c6 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Import Qz2f0 Qz1969 Qz2020 Qz195b Qz1959 Qz2bf Qz2b7 Qzed4 Qzee1 Qz123d Qz12c7 Qz17b9 Qz1912 Qz195a Qz1958 Qz1957 Qz2ff Qz31f Qz461 Qz45f Qz1965 Qzdf8.

Import Qz1964 Qz1b3a Qz202a Qz202b Qz1960 Qz1709 Qz945.
Import extra.
Import Qz1b3b Qz1b3f.
Import Qz195e Qzee1 Qz13cd Qz17b9 Qz1233.
Import Qz16b2 Qz13cc Qzee4 Qz2cb.

Import Qz202d Qz1ea0 Qz202c Qz1959 Qz347 Qz1c2b.


Import Qz1e9e Qz1ea1 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz47f Qz487 Qz2bc Qz485 Qz120d Qzdb Qzd9 Qze5 Qzd8a Qz31f Qzedb Qzed7 Qz17 Qzef9 Qz2b2 Qz162 Qz5 Qz3 Qz7e Qz324 Qz1 Qz2ff Qz1a3 Qz29f Qz843 Qz1197 Qz50 Qz51 Qz942 Qz2f5 Qz8c Qz123d Qzfc5.
Import Qz96 Qz52 Qz72.
Import Qz1e9f Qz201d Qz1c51 Qzfd1.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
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

Import Qzdd6 Qz93 Qz17e Qz1686 Qz45.

Import Qz400 Qz401 Qz436.
Import Qz16f4.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz3a5 Qz16f2 Qzdfe Qz6b7 Qzd57.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qzf80 Qzf11 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz161f Qz1614.
Import Qz16f0.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz15b9 Qz1604 Qz15c4 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7.
Import Qz1720 Qzdee Qze15 Qzdeb.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz1733 Qz17b7 Qz17b6 Qz1735 Qz17ba Qz461.
Import Qz12c7 Qz466 Qzdff Qze00.
Import Qz16db Qzde9.
Import Qzed4 Qzed9 Qzeda Qz4f4.
Import Qz1009.
Import Qzed3 Qz4f8 Qzed7 Qz17bb.
Import Qz4eb.
Import Qz2bf Qz90 Qz9df Qzd89 Qzd8d.


Import Qz4c Qz15f Qz172 Qz2a5 Qz4d.
Import Qz11 Qz11ef Qz95d Qz15e Qz8f Qz16f.
Import Qz11f2 Qz170 Qz1a7 Qz120f Qz485 Qz18a.
Import Qz613 Qz131 Qz29f.
Import Qz1c81.
Import Qz1c7e.
Import Qz1210 Qz1c82 Qz2030 Qz484 Qz1918.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz5f Qz63 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz101c Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1242 Qz124f Qz1243 Qz1244 Qz13a5.
Import Qz16ae Qz16af Qz1245 Qz16a2 Qz16a3 Qz16a4 LinDom LinRel Qz16a7 Qz3ac Qzcb0 Qz16b0.
Import Qz202f Qz16b1.
Import Qz1e9e Qz195c Qz2be Qzd9 Qz100d Qz2019 Qz843 Qzd91 Qz152 Qz487 ProtectedGlobal.
Import Qz39b.
Import Qz201a Qz1217 Qz113c.
Import Qz2033 Qz2034 Qz2035 Qz2036.
Import Qz201e Qz2037 Qz2038 Qz1c2b Qz1c51.
Import Qz2039 Qz203a Qz47e Qz47f.
Import Qz2f9 Qz203b Qz203d Qz2bc Qz1adc Qz1ae6.
Import Qz203e Qz202c Qz202e Qz1ea2.
Import Qzf38 Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2.
Import Qzf44.
Import Qz2f4 Qzf45 Qz34e.
Import Qzf48 Qzefc Qze5e.

Import Qzf4b Qz65a Qz659 Qz5f7.
Import Qz48c Qz1c8.
Import Qz865 Qz869 Qz442 Qz437.



Import Qz203f Qz13c6 Qzdf8 Qz45f Qz1a6d.
Import Qz1e86 Qz162 Qz1e87 Qz1e89 Qz1ecb Qz1e3b Qz2040.
Import Qz13bd Qz2043 Qz4ac Qz9ff.
Import Qz2044 Qz2046 Qz201d Qz2031.
Import Qz13a1 Qzf4c Qz2ff Qz4b Qz1bf Qz46 Qz4d1 Qz516 Qzf43 Qz2c4 Qzf Qz22 Qzf46 Qz13a2 Qz2f5 Qz352 Qzf4e Qz1a3 Qz2a3.
Import Qz13a3 Qz2e3 Qz2dc Qz850 Qz2cd Qz84e Qz2ce Qzd8a Qz2e4.
Import Qz60f.
Import Qzf4d.
Import Qz1.
Import Qz315.
Import Qz3e.
Import Qz316.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51.
Import Qz17 Qz355 Qz449 Qz2b2.

Import Qz151 Qz150 Qz2b8 Qz2b7 Qz19e.
Import Qz44b.
Import Qz44e Qz450 Qz44f Qz44a.
Import Qzf39 Qz45b Qz44d Qz2f0.
Import Qz1c5 Qz1c6 Qz8c Qzdb Qz1c1 Qz50 Qz7f Qz34d Qz3c Qz60 Qz2df Qz455 Qz451 Qz457 Qz250 Qz2c1 Qz251 Qz7e Qz5 Qz1d Qz45a Qz47c Qz1c2 Qzc Qz10 Qz3 Qz19d.
Import Qzf3a.
Import Qz453 Qz1b Qz4be Qzf47 Qz459 Qz25f Qz44c Qz454 Qz456.
Import ffi.
Import Qz480 Qz45.
Import Qz481.
Import Qz482 Qz484 Qz48c.
Import Qz960.
Import Qz2047 Qz1a6f Qz961 Qz1c8 Qz19 Qz485 Qz44f.
Import Qz16f1 Qz34d Qz2048 Qz94b Qz16db.
Import Qz2049 Qz13c1 Qz2c4.
Import Qz2033 Qzfc5.
Import Qz240d.
Import Qz19d ProtectedGlobal.
Import Qze4 Qz196 Qza8 Qz131 Qzdb.
Import Qz197.
Import Qz48 Qz150.
Import Qz198 Qz4d Qz14e Qz58 Qz199 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46.
Import Qz258 Qz172.
Import Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz2f1.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz124 Qz24f Qz1a0 Qz52 Qz126.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz4f0 Qz4f2 Qz2b0.
Import Qz2030.
Import Qz1b Qz204a.
Import Qz240e Qz240f Qz2411 Qz204d.
Import Qzfcc SiteEm Qzfd1 Qz2f4.
Import Qz34e Qz431 Qz1a3 Qz1c6 Qz2f3.
Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454 Qz51.

Import Qz45b.
Import Qz352 Qz2f5 Qz19e Qz2b7 Qz44e.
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
Import Qz14f Qz3fa Qza4.
Import Qz11f0 Qz7.
Import Qz1e9d Qz2be Qz1c7e Qz29f Qzd8 Qz50.
Import Qz100e Qz101c Qz1c80 Qz100d.
Import Qz47f Qz487 Qz2bc.
Import Qz11f1 Qz195c.
Import Qz306 Qz304 Qz303 Qz191 Qz3c Qz7e Qz105 Qz305 Qz2 Qz1 Qz95 Qz7a Qz5.
Import Qz3 Qz49 Qz8c Qz3e Qz195 Qz192 Qz194 Qzd7 Qz63 Qz13.
Import Qz1247 Qz2412 EndsPush Qz2ff4 Qz1e9e Qz2036 Qz2035 Qz202f Qz309 Qz2b8 Qz2031.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition fd_if:=match finish_dispatch with Seq a _=>a|_=>panLang.Skip end.
Definition fd_tail:=match finish_dispatch with Seq _ b=>b|_=>panLang.Skip end.
Definition fd_guard:=match fd_if with If g _ _=>g|_=>panLang.Const(n2w 0) end.
Definition fd_kind:=match fd_if with If _ a _=>a|_=>panLang.Skip end.
Definition fd_msg:=match fd_if with If _ _ b=>b|_=>panLang.Skip end.
Definition fd_arms:=match fd_msg with Seq a _=>a|_=>panLang.Skip end.
Example fd_shapes:finish_dispatch=Seq fd_if fd_tail /\fd_if=If fd_guard fd_kind fd_msg /\fd_msg=Seq fd_arms cleanup_copy.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example fd_ends:ends_push fd_kind=true /\ends_push fd_arms=true.
Proof. vm_compute;split;reflexivity. Qed.

(* min stores nothing, so it keeps every memory cell. *)
Definition sfm(f:funname):bool:=memb f[strlit "min"].
Example sfm_table:forallb(excluded_entry stmark sfm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma min_keeps {F}(x z:state 64 F) args p ls rt r a:code x=guest_table ->
Qz7e.entry_call x(strlit "min")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->memory z a=memory x a.
Proof.
intros C En Run;pose proof(entry_body x _ _ p ls rt C En)as ->.
pose proof(excluded_body _ _ sfm_table _ _ _ _ _ _ C En eq_refl)as Xb.
assert(Ce:code(set_locals ls(dec_clock x))=guest_table)by exact C.
assert(Sep:table_writes_separate(bodyof(strlit "min"))(set_locals ls(dec_clock x))a).
{ split.
- intros e value s dst v R;pose proof(excluded_reach stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N.
- intros e value s dst R;pose proof(excluded_reach stmark sfm sfm_table _ _ _ s Ce Xb R)as N;discriminate N. }
exact(run_memory_cell _ _ a Ce Sep(bodyof(strlit "min"),set_locals ls(dec_clock x))(reached_root _ _)ltac:(vm_compute;reflexivity)r z Run).
Qed.

(* The message cleanup copy (min, then an optional memcpy below prev) keeps the parent height cell. *)
Lemma copy_keeps16(fin m w:state 64 HostMemory.HostMemory) child rec parent prev:
finish_entry_facts fin child rec parent prev ->
lreach(function_body guestFn_finish_child)fin cleanup_copy m ->evaluate(cleanup_copy,m)=(None,w) ->
memory w(parent+n2w 16)%w=memory m(parent+n2w 16)%w.
Proof.
intros(rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38) P E.
pose proof(path_mapped _ _ _ _ H1(lreach_reached _ _ _ _ P))as Mm.
rewrite cc_eq in E,P.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock m=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock m)))as[[r0|]z]eqn:Run;[destruct r0 as[| | | |val|tag exn|evt]|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate E].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
set(c:=set_var(strlit "actual")val(set_locals(locals m)z))in *.
destruct(evaluate(_,c))as[r' last]eqn:Body in E;injection E as -> <-.
assert(En:Qz7e.entry_call m(strlit "min")[Var Local(strlit "out_size");child_gas_load 128]b ls rt)by exact(ex_intro _ vs(conj A(conj L Ck))).
assert(Kc:memory c(parent+n2w 16)%w=memory m(parent+n2w 16)%w)by exact(min_keeps m z _ b ls rt _ _(proj1 Mm)En Run).
pose proof(lrs _ _ _ _ _ _ P(l_cont _ _ _ _ _ m b ls rt val z En Run
ltac:(first[exact S1|exact(eq_sym S1)|exact S2|exact(eq_sym S2)])ltac:(first[exact S2|exact(eq_sym S2)|exact S1|exact(eq_sym S1)])))as Pc.
change(memory last(parent+n2w 16)%w=memory m(parent+n2w 16)%w);rewrite <-Kc.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(eval c _)as[[[g]| | ]|]eqn:G;try discriminate Body.
pose proof(lrs _ _ _ _ _ _ Pc(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,Body.
- destruct(discard_none_inv c last _ _ Body)as(vs2 & b2 & ls2 & rt2 & v2 & u2 & A2 & L2 & Ck2 & Run2 & ->).
assert(Cc:code c=guest_table)by(unfold c;exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 Mm))).
assert(En2:Qz7e.entry_call c(strlit "memcpy")_ b2 ls2 rt2)by exact(ex_intro _ vs2(conj A2(conj L2 Ck2))).
destruct(memcpy_entry_words c _ b2 ls2 rt2 Cc En2)as(d & src & n & Av).
destruct(finish_copy_below fin c copy_call _ rec parent prev fp H1 H3 H4 H7 H25 H26 H27 H28 H29 H9 H30 Pb ltac:(split;reflexivity)d src n Av)as(Bd & Nb & Db).
change(memory u2(parent+n2w 16)%w=memory c(parent+n2w 16)%w).
apply(memcpy_wkeep c u2 _ b2 ls2 rt2 _ prev prev d src n Cc En2 Av Nb Db Run2).
destruct H7 as(FpL & FpH & _);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;lia.
- rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as <-;reflexivity.
Qed.

(* The If part of finish_dispatch ends with the parent height raised by one. *)
Theorem dispatch_branch_height(fin ds w:state 64 HostMemory.HostMemory) child rec parent prev:
finish_entry_facts fin child rec parent prev ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16 /\gas_cell mid parent 232=gas_cell fin parent 232 /\gas_cell mid parent 8=gas_cell fin parent 8) ->
lreach(function_body guestFn_finish_child)fin fd_if ds ->evaluate(fd_if,ds)=(None,w) ->
exists sp cap,gas_cell fin parent 16=panSem.Word sp /\gas_cell fin parent 232=panSem.Word cap /\w2n sp<w2n cap /\
gas_cell w parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr P E.
destruct(facts_push_height fin child rec parent prev EF Cr)as(sp & cap & S & C & Room & Site).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
destruct fd_shapes as(_ & Fi & Fm).
rewrite Fi in P,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval ds fd_guard)as[[[g]| | ]|]eqn:G;try discriminate E.
pose proof(lrs _ _ _ _ _ _ P(l_branch _ _ _ _ _ G))as Pb.
destruct(negb _)in Pb,E.
- exact(ends_push_height _ fin parent sp Site(fd_kind,ds)Pb(proj1 fd_ends)w E).
- rewrite Fm in Pb,E.
destruct(seq_done _ _ _ _ E)as(m1 & Ea & Ec).
pose proof(ends_push_height _ fin parent sp Site(fd_arms,ds)(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))(proj2 fd_ends)m1 Ea)as Hm.
pose proof(lrs _ _ _ _ _ _ Pb(l_seqr _ _ _ _ Ea))as Pc.
unfold gas_cell in *;rewrite(copy_keeps16 fin m1 w child rec parent prev EF Pc Ec);exact Hm.
Qed.
End Qz2ff5.

Module Qz2ff6.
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
Import Qz17.
Import Qz5f Qz4b.
Import Parameters.
Import Qz1ad.
Import Qz2f7 Qz2f8.

Import Qz347.
Import Qz348 Qz2be Qz2f6.
Definition finish_pc_tail:prog 64:=Seq(Call(Some(None,None))(strlit "pc_add")[Const(n2w 1)]) (panLang.Return(Const(n2w 0))).
Definition finish_scratch:=release_call(strlit "scratch_release")(mark_arg(local_mark(strlit "child_mark"))).
Definition finish_frame:=release_call(strlit "frame_mem_release")(mark_arg(local_mark(strlit "child_mem_mark"))).
Example finish_arena_code:cleanup_release=Seq finish_scratch(Seq finish_frame finish_pc_tail).
Proof. reflexivity. Qed.
End Qz2ff6.

Module Qz2ff7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import Qz2f9 Qzd8a Qz7e Qz19d Qz5 Qz3 Qz1958 Qz1957 Qze5 Qz46 Qz2bf Qz17 ProtectedGlobal Qz2f5 Qz944 Qz945 Qz12c7 Qz464 Qz51 Qz12dd Qz65a Qz659 Qz1242 Qz13ac Qzee1 Qz16b2 Qz942 Qz352 Qz100d Qz31f Qz1a3 Qz461 Qz2b7 Qz123d Qz45b Qzdb Qz347.
Import panSem.
Import Qz1242 Qz1240 Qz93e.
Import Qzdff Qze00 Qz17b8 Qz466 Qz1d.
Import Qz1233 Qz195d Qzdf8.
Import Qz1733 Qz17b7 Qz17ba Qz17bb Qz17b9 Qz1959 Qz191f Qz461 Qz45f Qz45b Qzd8a Qz2b2 Qz1 Qz5 Qz3 Qz19d Qz2ff Qz17 Qz13e8 Qze5f Qzd57 Qz260 Qzdb Qz1bf ProtectedGlobal Qz1958 Qz1957 Qz31f Qzd6b Qzd62 Qz2bf Qzed4 Qzee1 Qz123d Qz2f0 Qz464 Qz162 Qz4b Qz183 Qz50 Qze5.
Import Qz195c Qz196c Qz196b Qz177c Qz39b Qz153 Qzd7e Qzdbc Qz843 Qz195f Qz196d Qz196e Qz1709 Qz1964 Qz7f.
Import Qz29f Qz191 Qz51 Qz1c27 Qz944 Qz2f4 Qz2f5 Qz942 Qz1247 Qz454 Qz12c7 Qz195b Qz7e.
Import Qz100d Qz1c2a Qz1a3 Qz1c28 Qz151 Qz44f Qz3e Qz1c29 Qz16dc.
Import lemmas.
Import Qz3 Qz5 Qz1 Qz90 Qz9df Qzd89 Qze5 Qzd8a Qzd8d Qz251 Qz2a3 Qz1c5 Qz7e Qz50.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f.
Import Qzede Qzedb.
Import Qzfc4 Qz4f8 Qz4fa Qzedf Qzdef Qz2bf Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qzfd0 RunInvCont Qzfc9 Qzfac Qzf95 Qzf9e.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz4b Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz7f Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9.
Import alignment.
Import alist.
Import Qz1d Qz3 Qz5 Qz17 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz9d3 Qz1c6 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Import Qz2f0 Qz1969 Qz2020 Qz195b Qz1959 Qz2bf Qz2b7 Qzed4 Qzee1 Qz123d Qz12c7 Qz17b9 Qz1912 Qz195a Qz1958 Qz1957 Qz2ff Qz31f Qz461 Qz45f Qz1965 Qzdf8.

Import Qz1964 Qz1b3a Qz202a Qz202b Qz1960 Qz1709 Qz945.
Import extra.
Import Qz1b3b Qz1b3f.
Import Qz195e Qzee1 Qz13cd Qz17b9 Qz1233.
Import Qz16b2 Qz13cc Qzee4 Qz2cb.

Import Qz202d Qz1ea0 Qz202c Qz1959 Qz347 Qz1c2b.


Import Qz1e9e Qz1ea1 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz47f Qz487 Qz2bc Qz485 Qz120d Qzdb Qzd9 Qze5 Qzd8a Qz31f Qzedb Qzed7 Qz17 Qzef9 Qz2b2 Qz162 Qz5 Qz3 Qz7e Qz324 Qz1 Qz2ff Qz1a3 Qz29f Qz843 Qz1197 Qz50 Qz51 Qz942 Qz2f5 Qz8c Qz123d Qzfc5.
Import Qz96 Qz52 Qz72.
Import Qz1e9f Qz201d Qz1c51 Qzfd1.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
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

Import Qzdd6 Qz93 Qz17e Qz1686 Qz45.

Import Qz400 Qz401 Qz436.
Import Qz16f4.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz3a5 Qz16f2 Qzdfe Qz6b7 Qzd57.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qzf80 Qzf11 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz161f Qz1614.
Import Qz16f0.
Import Qz9fd Qzd6b Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz15b9 Qz1604 Qz15c4 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qz183 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7.
Import Qz1720 Qzdee Qze15 Qzdeb.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz1733 Qz17b7 Qz17b6 Qz1735 Qz17ba Qz461.
Import Qz12c7 Qz466 Qzdff Qze00.
Import Qz16db Qzde9.
Import Qzed4 Qzed9 Qzeda Qz4f4.
Import Qz1009.
Import Qzed3 Qz4f8 Qzed7 Qz17bb.
Import Qz4eb.
Import Qz2bf Qz90 Qz9df Qzd89 Qzd8d.


Import Qz4c Qz15f Qz172 Qz2a5 Qz4d.
Import Qz11 Qz11ef Qz95d Qz15e Qz8f Qz16f.
Import Qz11f2 Qz170 Qz1a7 Qz120f Qz485 Qz18a.
Import Qz613 Qz131 Qz29f.
Import Qz1c81.
Import Qz1c7e.
Import Qz1210 Qz1c82 Qz2030 Qz484 Qz1918.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz5f Qz63 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz101c Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1242 Qz124f Qz1243 Qz1244 Qz13a5.
Import Qz16ae Qz16af Qz1245 Qz16a2 Qz16a3 Qz16a4 LinDom LinRel Qz16a7 Qz3ac Qzcb0 Qz16b0.
Import Qz202f Qz16b1.
Import Qz1e9e Qz195c Qz2be Qzd9 Qz100d Qz2019 Qz843 Qzd91 Qz152 Qz487 ProtectedGlobal.
Import Qz39b.
Import Qz201a Qz1217 Qz113c.
Import Qz2033 Qz2034 Qz2035 Qz2036.
Import Qz201e Qz2037 Qz2038 Qz1c2b Qz1c51.
Import Qz2039 Qz203a Qz47e Qz47f.
Import Qz2f9 Qz203b Qz203d Qz2bc Qz1adc Qz1ae6.
Import Qz203e Qz202c Qz202e Qz1ea2.
Import Qzf38 Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2.
Import Qzf44.
Import Qz2f4 Qzf45 Qz34e.
Import Qzf48 Qzefc Qze5e.

Import Qzf4b Qz65a Qz659 Qz5f7.
Import Qz48c Qz1c8.
Import Qz865 Qz869 Qz442 Qz437.



Import Qz203f Qz13c6 Qzdf8 Qz45f Qz1a6d.
Import Qz1e86 Qz162 Qz1e87 Qz1e89 Qz1ecb Qz1e3b Qz2040.
Import Qz13bd Qz2043 Qz4ac Qz9ff.
Import Qz2044 Qz2046 Qz201d Qz2031.
Import Qz13a1 Qzf4c Qz2ff Qz4b Qz1bf Qz46 Qz4d1 Qz516 Qzf43 Qz2c4 Qzf Qz22 Qzf46 Qz13a2 Qz2f5 Qz352 Qzf4e Qz1a3 Qz2a3.
Import Qz13a3 Qz2e3 Qz2dc Qz850 Qz2cd Qz84e Qz2ce Qzd8a Qz2e4.
Import Qz60f.
Import Qzf4d.
Import Qz1.
Import Qz315.
Import Qz3e.
Import Qz316.
Import Qz324 Qz1ad.
Import Qz325 Qz319.
Import Qz326.
Import Qz346 Qz347 Qz348.
Import Qz349 Qz31f Qz323.
Import Qz34b Qz196 Qz2e.
Import Qzd7 Qze5 Qz353 Qz1a2.
Import Qz354 Qz2b9 Qz51.
Import Qz17 Qz355 Qz449 Qz2b2.

Import Qz151 Qz150 Qz2b8 Qz2b7 Qz19e.
Import Qz44b.
Import Qz44e Qz450 Qz44f Qz44a.
Import Qzf39 Qz45b Qz44d Qz2f0.
Import Qz1c5 Qz1c6 Qz8c Qzdb Qz1c1 Qz50 Qz7f Qz34d Qz3c Qz60 Qz2df Qz455 Qz451 Qz457 Qz250 Qz2c1 Qz251 Qz7e Qz5 Qz1d Qz45a Qz47c Qz1c2 Qzc Qz10 Qz3 Qz19d.
Import Qzf3a.
Import Qz453 Qz1b Qz4be Qzf47 Qz459 Qz25f Qz44c Qz454 Qz456.
Import ffi.
Import Qz480 Qz45.
Import Qz481.
Import Qz482 Qz484 Qz48c.
Import Qz960.
Import Qz2047 Qz1a6f Qz961 Qz1c8 Qz485.
Import Qz16f1 Qz2048 Qz94b Qz16db.
Import Qz2049 Qz13c1 Qz2c4.
Import Qz2033 Qzfc5.
Import Qz240d.

Import Qz196.
Import Qz197.
Import Qz48.
Import Qz14e Qz199.
Import Qz19a Qze2 Qz122.
Import MessageFields.
Import Qz258 Qz172.
Import Qz2a6.
Import Qz2ec.
Import Qz2ee Qz1c1 Qz2f1.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz124 Qz24f Qz1a0 Qz52 Qz126.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz4f0 Qz4f2 Qz2b0.
Import Qz2030.
Import Qz204a.
Import Qz240e Qz240f Qz2411 Qz204d.
Import Qzfcc SiteEm Qzfd1.
Import Qz34e Qz431 Qz1c6 Qz2f3.
Import Qz455.
Import Qz1c2 Qz459 Qz45a Qz457 Qz454.

Import Qz45b.
Import Qz44e.
Import Qz45c Qz451 Qz1c5 Qz90 Qz1bf.
Import Qz45d Qz45e.

Import Qz45f.
Import Qz460.
Import Qz46f.
Import Qz470.
Import Qz471 Qz472.
Import Qz473 Qz475.
Import Qz2cd Qz2c1.
Import Qz2d4 Qz2bf Qz152 Qz2ce Qz2e4 Qz2e3.
Import Qz14f Qz3fa Qza4.
Import Qz11f0.
Import Qz1e9d Qz1c7e Qz29f Qz50.
Import Qz100e Qz101c Qz1c80.
Import Qz47f Qz487.
Import Qz11f1 Qz195c.
Import Qz306 Qz304 Qz303 Qz191 Qz105 Qz305 Qz95 Qz7a.
Import Qz195 Qz192 Qz194 Qzd7 Qz13.
Import Qz1247 Qz2412 EndsPush Qz2ff4 Qz1e9e Qz2036 Qz2035 Qz202f Qz309 Qz2031.
Import Qz3c3 Qz2a5 Qz198 Qz2b9 Qz4ab Qz4ad Qz2cb Qz2f5.
Import Qz19d Qz93f Qz9b0 Qzee0.
Import Qz1a3 Qz940 Qz941 Qz942 Qz943 Qzee4 Qzee5 Qzee6 Qzee7 Qz4ac Qz6d1 Qz2b2 Qz43e Qz31a Qz2f4 Qzeea Qzeeb Qzeee Qzeef Qz2b4 Qzfa3 Qzd91 Qza8 Qz93e ProtectedGlobal Qz337.
Import Qzeed Qzee9 Qz440 Qz444.
Import Qz131.
Import Qz3 Qz5 Qza Qz19 Qz25 Qz26 Qz1b Qz7 Qz9 Qz4 Qz18.
Import Qz73 Qz30 Qz72.
Import Qz8d Qz7b Qzd6 Qzcf Qzce Qzc Qz10 Qz7d.
Import Qz49 Qz63 Qz58 Qz7f Qz4c.
Import Qz4d Qz64.
Import Qzd8.
Import Qzd9.

Import Qzda.
Import Qzdb Qz4a Qza6 Qze4 Qz3e Qz6f.
Import Qze5.
Import Qz150.
Import Qz352.
Import Qz44a Qz324 Qz323 Qz2b8 Qz2b7 Qz19e Qz7e Qz8c.
Import Qz34d Qz2bc.
Import Qz47b Qz51.
Import Qz2044 Qzfa4 Qz44f Qz2045 Qz1ea2 Qz100d.
Import Qz2046 Qz450 Qz151 Qzf4e Qz46.
Import Qz2a7 Qz2a8.

Import Qz5f Qz4b.
Import Qz1ad.
Import Qz2f7 Qz2f8.

Import Qz347.
Import Qz348 Qz2be Qz2f6.
Import Qz1 Qz2 Qzb Qz17 Qz1f Qz23 Qz20 Qz31 Qz32.
Import Qz12 Qz27 Qz3c.
Import Qz3d Qz34.

Import Qz5 Qz3 Qz0.
Import Qz13 Qz7 Qz8 Qza Qz9 Qz2a Qzb.
Import Qz3e Qz3f Qz18.
Import Qz40 Qz1b Qz3c.
Import Qz5c Qz5e Qz62 Qz46 Qz61 Qz60.
Import Qz42 Qz64.
Import Qz65 Qz51 Qz52.
Import Qz44 Qz66 Qz6c Qz6b Qz6e.
Import Qz6f Qz41 Qz48 Qz47.
Import Qz4e Qz4d Qz4c Qz49 Qz5f Qz4a.
Import Qz58 Qz63.
Import GasLimit.
Import Qz7f Qz8f Qzc Qz10 Qz93.
Import Qz2f5.
Import Qz351 Qz2ee.
Import Qz151.
Import Qzfa4 Qzd91 Qz843.
Import Qz2ff5 Qz204b Qz2ff6 Qz124 Qz352 Qz1e9f Qz347 Qz2be.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition cr_ev:=match creation_rest with Seq a _=>a|_=>panLang.Skip end.
Definition cr_cur:=match creation_rest with Seq _(Seq b _)=>b|_=>panLang.Skip end.
Example cr_shape:creation_rest=Seq cr_ev(Seq cr_cur finish_dispatch) /\cr_ev=Assign Global(strlit "ev")(Var Local(strlit "parent")) /\
exists e,cr_cur=Assign Global(strlit "cur_cont")e.
Proof. vm_compute;split;[reflexivity|split;[reflexivity|eexists;reflexivity]]. Qed.
Example fh_checks:no_return cr_ev=true /\no_return cr_cur=true /\no_return fd_if=true /\keeps_key(strlit "ev")leaves_active fd_if=true /\fd_tail=cleanup_release.
Proof. vm_compute;repeat split;reflexivity. Qed.

(* The release/pc_add tail keeps the parent height cell when ev is the parent. *)
Lemma tail_keeps16 {F}(w t:state 64 F) rv parent:
code w=guest_table ->FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent) ->
evaluate(fd_tail,w)=(Some(panSem.Return rv),t) ->memory t(parent+n2w 16)%w=memory w(parent+n2w 16)%w.
Proof.
intros C Ev E.
destruct fh_checks as(_ & _ & _ & _ & Tl);rewrite Tl,finish_arena_code in E.
destruct(seq_return_after _ _ _ _ _(frame_statement_exit finish_scratch eq_refl)E)as(u & S & Next).
destruct(seq_return_after _ _ _ _ _(frame_statement_exit finish_frame eq_refl)Next)as(v & Fc & Tail).
destruct(release_call_effect(strlit "scratch_release")(strlit "scratch_ptr")(mark_arg(local_mark(strlit "child_mark")))w u ltac:(vm_compute;reflexivity)C S)as(m1 & _ & G1 & M1 & _).
assert(Cu:code u=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ S)C).
destruct(release_call_effect(strlit "frame_mem_release")(strlit "frame_mem_ptr")(mark_arg(local_mark(strlit "child_mem_mark")))u v ltac:(vm_compute;reflexivity)Cu Fc)as(m2 & _ & G2 & M2 & _).
assert(Cv:code v=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Fc)Cu).
unfold finish_pc_tail in Tail.
destruct(call_then_return _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & value & z & Ar & Lr & Cr & Er).
assert(Lp:FLOOKUP guest_table(strlit "pc_add")=Some([(strlit "n",One)],(function_body guestFn_pc_add,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lr;rewrite Cv,Lp in Lr;destruct(_ && _)%bool in Lr;[injection Lr as <- _ _|discriminate Lr].
assert(Evv:FLOOKUP(globals(set_locals ls(dec_clock v)))(strlit "ev")=Some(ValWord parent)).
{ change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord parent));rewrite G2,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|].
rewrite G1,FLOOKUP_UPDATE;destruct(decide _)as[X|_];[discriminate X|exact Ev]. }
destruct(pc_add_keeps_slot _ z parent value 16 ltac:(vm_compute;reflexivity) ltac:(discriminate) Evv Cr)as(Mz & _).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;[injection Er as _ <-|discriminate Er].
cbn[memory set_locals empty_locals];rewrite Mz;change(memory v(parent+n2w 16)%w=memory w(parent+n2w 16)%w);rewrite M2,M1;reflexivity.
Qed.

(* A completed finish run ends with the parent height raised by one from its entry value, which had room. *)
Theorem finish_height(fin t:state 64 HostMemory.HostMemory) rv child rec parent prev:
finish_entry_facts fin child rec parent prev ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16 /\gas_cell mid parent 232=gas_cell fin parent 232 /\gas_cell mid parent 8=gas_cell fin parent 8) ->
evaluate(function_body guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
exists sp cap,gas_cell fin parent 16=panSem.Word sp /\gas_cell fin parent 232=panSem.Word cap /\w2n sp<w2n cap /\
gas_cell t parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros EF Cr Run.
pose proof EF as(rd' & cp' & hp' & ew' & b' & sp' & cap' & fp' & _ & M & _ & Cur & _ & G0 & _).
destruct(finish_parent_split fin t rv rec parent Cur G0 Run)
as(sn & mid & u & Psn & Msn & Gsn & Fsn & Csn & Pre & Pmid & Rest & Mt & Ct & Gt & Hr & Hp).
assert(Csn':code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Pm:has_word mid(strlit "parent")parent)by(unfold has_word;rewrite(frame_slot_sound(strlit "parent")creation_finish_prefix eq_refl _ _ _ Pre I);exact Hp).
destruct cr_shape as(Sh & Sev & (e8 & Scur)).
destruct fh_checks as(Nev & Ncur & Nif & Kif & _).
rewrite Sh in Rest,Pmid.
destruct(seq_return_after cr_ev _ mid _ _(fun a b x Bad=>no_return_sound(cr_ev,a)Nev _ _ Bad x eq_refl)Rest)as(a1 & A1 & R1).
destruct(seq_return_after cr_cur _ a1 _ _(fun a b x Bad=>no_return_sound(cr_cur,a)Ncur _ _ Bad x eq_refl)R1)as(ds & A2 & R2).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ Pmid(l_seqr _ _ _ _ A1))(l_seqr _ _ _ _ A2))as Pds.
assert(Cds:code ds=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ A2)(eq_trans(evaluate_code_invariant _ _ _ _ A1)Cm)).
rewrite Sev in A1;destruct(global_assign_keys _ _ _ _ A1)as((v1 & V1 & G1) & _).
cbn[eval]in V1;unfold has_word in Pm;rewrite Pm in V1;injection V1 as <-.
rewrite Scur in A2;destruct(global_assign_keys _ _ _ _ A2)as(_ & K2).
assert(Evds:FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent))by(rewrite K2 by(intro X;vm_compute in X;discriminate X);exact G1).
rewrite(proj1 fd_shapes)in R2,Pds.
destruct(seq_return_after fd_if fd_tail ds _ _(fun a b x Bad=>no_return_sound(fd_if,a)Nif _ _ Bad x eq_refl)R2)as(w & Ei & Et).
destruct(dispatch_branch_height fin ds w child rec parent prev EF Cr(lrs _ _ _ _ _ _ Pds(l_seql _ _ _))Ei)as(sp & cap & S & C & Room & Hw).
exists sp,cap;split;[exact S|split;[exact C|split;[exact Room|]]].
assert(Cw:code w=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Ei)Cds).
assert(Evw:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))
by(rewrite(run_keeps_key _ _(proj1 active_writer_table)(fd_if,ds)Cds Kif None w Ei);exact Evds).
unfold gas_cell in *;rewrite Mt,(tail_keeps16 w u rv parent Cw Evw Et);exact Hw.
Qed.
End Qz2ff7.

Module Qz2ff8.
Import Qz39b Qz46.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz13a1 Qzf4c Qzf47 Qz34d Qz455 Qzf4d Qz1d.
Import Qz4be Qz7e Qz2ff Qz17 Qz5 Qz3 Qz1c5.
Import Qzdb Qz4b Qz50 Qz516 Qzf43 Qzf Qz1c6.
Import Qzd8a Qz2f0 Qz22 Qz13a2 Qz2f5 Qz352 Qzf4e.
Import Qz1a3 Qz2a3 Qze5 Qz100d Qz162 Qz151 Qz44f.
Import Qzedb Qz4ac Qz25f Qz1b Qz2c3 Qzfc Qz202c.
Import Qz1c51 Qz2bc Qz5f2 Qz1217 Qz113c Qz1ea2 Qz203d.
Import Qz1adc Qz1ae6 Qz13ad Qz204d Qz13b3.
Import Qz204e Qz206b Qzf10 Qz1a81 Qz21ec.
Import Qz1a82.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import asm.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.

Import extra.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Local Opaque evaluate.
Open Scope N_scope.
Lemma timed_epilogue_high_at_prefix input ctxt s0 k lower head pre site fin a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->lower+1<=clock pre ->
reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head pre ->enters_loop frame_guard pre=true ->
reached Qz1d.entry_call start frame_iteration(dec_clock pre) ->
follows_route finish_edges frame_iteration(dec_clock pre)finish_invocation site ->
child_run finish_invocation site Qz34d.finish_body fin ->
w2n heap_limit<=w2n a ->memory fin a=memory(dec_clock pre)a.
Proof.
intros D start (Live & Restore & _) Late H P On At Route Edge High.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mi.
assert(Fin:state_frame fin=state_frame site)by(inversion Edge;reflexivity).
destruct(classic(unchanged_epilogue_entry(dec_clock pre)))as[Same|Dirty].
- pose proof(clean_nested_finish_frame _ site fin(proj1 Mi)Route Fin Same)as E.
change(memory(state_frame fin)a=memory(state_frame(dec_clock pre))a);rewrite E;reflexivity.
- destruct(finish_route_epilogue _ site (proj1 Mi)Route)as(mid & ep & Step & Mid & Run & End).
assert(Mm:mapped mid)by(change(mapped(state_frame mid));rewrite Mid;exact Mi).
change(memory(state_frame fin)a=memory(state_frame(dec_clock pre))a);rewrite Fin,End,<-Mid.
change(memory ep a=memory mid a).
destruct(classic(FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord(n2w 0))))as[Zero|Populated].
+ pose proof(empty_epilogue_state mid ep (proj1 Mm) Zero Run)as Eq.
change(memory(state_frame ep)a=memory(state_frame mid)a);now rewrite Eq.
+ destruct(installed_frame_words input ctxt s0 k Qz1d.entry_call frame_iteration (dec_clock pre)(strlit "ev") D At ltac:(cbn;auto))as(child & Ev).
pose proof(finish_route_reaches_epilogue _ _ _ Route Step)as AtMid.
assert(F:active_child fin child).
{ unfold active_child;change(FLOOKUP(globals(state_frame fin))(strlit "ev")=Some(ValWord child)).
rewrite Fin,End;change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child)).
rewrite(run_keeps_key _ _ (proj1 active_writer_table)(epilogue_call,mid)(proj1 Mm) eq_refl _ _ Run).
change(FLOOKUP(globals(state_frame mid))(strlit "ev")=Some(ValWord child));now rewrite Mid. }
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ At (route_reaches _ _ _ _ _ Route)) Edge)as Hit.
pose proof(Live head pre child H P On Late Ev)as Seed.
assert(S:nested_child_rows mid child)by exact(nested_rows_same_heap (dec_clock pre) mid child
(f_equal (@memory _ _)Mid)(f_equal (@memaddrs _ _)Mid)(f_equal (@be _ _)Mid)Seed).
exact(proj1(proj2(live_epilogue mid ep child Mm S(live_replay_data_frame _ _ child Mid
(Restore head pre site fin child H P On Late Route Fin Hit Ev(or_introl Dirty)))Run))a High).
Qed.
Theorem timed_entry_transport input ctxt s0 k lower head(x:state 64 HostMemory.HostMemory) ep en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->lower+1<=clock x ->
reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
reached Qz1d.entry_call start frame_iteration(dec_clock x) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
(forall a,w2n heap_limit<=w2n a ->memory en a=memory(dec_clock x)a) /\
(forall key,List.In key [strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->
FLOOKUP(globals en)key=FLOOKUP(globals(dec_clock x))key).
Proof.
intros D start Layout Late H Pre On Iter Route Edge.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(reached_child _ _ _ _ _ _(route_reaches _ _ _ _ _ Route)Edge)as Visit.
split.
- intros a Hi;exact(timed_epilogue_high_at_prefix input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Hi).
- intros key Key;destruct Key as[<-|[<-|[<-|[<-|[]]]]].
+ exact(finish_entry_cursor_key _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+ exact(finish_entry_cursor_key _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
+ exact(finish_entry_cursor_key _ _(strlit "cur_cont")ltac:(cbn;tauto)(proj1 Mx)Visit).
+ exact(finish_entry_current_key _ _(strlit "ev")ltac:(left;reflexivity)(proj1 Mx)Visit).
Qed.
Theorem timed_finish_entry_from_start input ctxt s0 k lower head(x en ep:state 64 HostMemory.HostMemory) child rec parent prev(rd cp base sp cap fp:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->lower+1<=clock x ->
reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
reached Qz1d.entry_call start frame_iteration(dec_clock x) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
reached Qz1d.entry_call start Qz34d.finish_body en ->
scratchStart<=w2n rec ->w2n rec+104<=scratchEnd ->
(((forall a,parent_watch parent prev a ->scratch_order(w2n a)(globals (dec_clock x))))) ->
((FLOOKUP(globals (dec_clock x))(strlit "ev")=Some(ValWord child))) ->
((FLOOKUP(globals (dec_clock x))(strlit "cur_cont")=Some(ValWord rec))) ->
((memory (dec_clock x) rec=Word parent)) ->
((gas_cell (dec_clock x) rec 0=panSem.Word parent)) ->
((frame_record child)) ->
((frame_record parent)) ->
((w2n child+280<=w2n prev)) ->
((w2n prev+104<=w2n parent)) ->
((scratchStart<=w2n prev)) ->
((placed_stack (dec_clock x) parent)) ->
((gas_cell (dec_clock x) parent 144=panSem.Word rd)) ->
((gas_cell (dec_clock x) parent 216=panSem.Word cp)) ->
(((cp=n2w 0 \/w2n rd+w2n cp<=w2n prev))) ->
((gas_cell (dec_clock x) parent 8=panSem.Word base)) ->
((gas_cell (dec_clock x) parent 16=panSem.Word sp)) ->
((gas_cell (dec_clock x) parent 232=panSem.Word cap)) ->
((w2n sp<w2n cap)) ->
((w2n cap<=1024)) ->
((w2n base+32*w2n cap<=w2n parent)) ->
(((w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base))) ->
((holds(suspended_output parent rec)(memory (dec_clock x)))) ->
((placed_frame_buffer (dec_clock x) parent)) ->
((FLOOKUP(globals (dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp))) ->
((w2n fp<=w2n prev)) ->
(((forall ds a,lreach(function_body guestFn_finish_child)en finish_dispatch ds ->memory ds=memory en ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart))) ->
(((forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell en parent 16))) ->
(((forall ds v a,lreach(function_body guestFn_finish_child)en finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) ->
((rollback_ready en child)) ->
(((forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child))) ->
(((forall x args body ls rt,lreach(function_body guestFn_finish_child)en incorporate_success_call x ->
Qz7e.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
owned_merge_log(set_locals ls(dec_clock x))parent(incorp_watch parent prev) /\repayment_union_sites x(incorp_watch parent prev)))) ->
finish_entry_facts en child rec parent prev.
Proof.
intros D start Layout Late H Pre On Iter Route Edge Ven Rlo Rhi X0 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 X14 X18 X19 X20 X21 X22 X23 X24 X26 X27 X28 X29 X32 X33 X35 X36 X37 X38.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct(timed_entry_transport input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi & Keys).
assert(Pk:forall off,off<280 ->memory en(parent+n2w off)%w=memory(dec_clock x)(parent+n2w off)%w)by(intros off O;exact(parent_cell_kept(dec_clock x)en parent rec Hi X7 Rlo Rhi off O)).
assert(R0:memory en(rec+n2w 0)%w=memory(dec_clock x)(rec+n2w 0)%w)by exact(rec_cell_kept(dec_clock x)en rec Hi Rlo Rhi 0 ltac:(lia)).
assert(E0:((forall a,parent_watch parent prev a ->scratch_order(w2n a)(globals en))))by(intros a A;eapply scratch_order_kept;[exact Keys|exact(X0 a A)]).
assert(E2:(FLOOKUP(globals en)(strlit "ev")=Some(ValWord child)))by(rewrite(Keys(strlit "ev"))by(cbn;tauto);exact X2).
assert(E3:(FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact X3).
assert(E28:(FLOOKUP(globals en)(strlit "frame_mem_ptr")=Some(ValWord fp)))by(rewrite(Keys(strlit "frame_mem_ptr"))by(cbn;tauto);exact X28).
assert(E4:(memory en rec=Word parent))by(pose proof R0 as R;rewrite(proj1 WORD_ADD_0)in R;rewrite R;exact X4).
assert(E5:(gas_cell en rec 0=panSem.Word parent))by(unfold gas_cell in *;rewrite R0;exact X5).
assert(E12:(gas_cell en parent 144=panSem.Word rd))by(unfold gas_cell in *;rewrite Pk by lia;exact X12).
assert(E13:(gas_cell en parent 216=panSem.Word cp))by(unfold gas_cell in *;rewrite Pk by lia;exact X13).
assert(E18:(gas_cell en parent 8=panSem.Word base))by(unfold gas_cell in *;rewrite Pk by lia;exact X18).
assert(E19:(gas_cell en parent 16=panSem.Word sp))by(unfold gas_cell in *;rewrite Pk by lia;exact X19).
assert(E20:(gas_cell en parent 232=panSem.Word cap))by(unfold gas_cell in *;rewrite Pk by lia;exact X20).
assert(E11:(placed_stack en parent))by exact(placed_stack_kept(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X11).
assert(E26:(holds(suspended_output parent rec)(memory en)))by exact(suspended_kept(dec_clock x)en parent rec Hi X7 Rlo Rhi X26).
assert(E27:(placed_frame_buffer en parent))by exact(placed_buffer_kept(dec_clock x)en parent rec Hi Keys X7 Rlo Rhi X27).
exact(finish_entry_reduce input ctxt s0 k en child rec parent prev rd cp base sp cap fp D Ven E0 Men E2 E3 E4 E5 X6 X7 X8 X9 X10 E11 E12 E13 X14 E18 E19 E20 X21 X22 X23 X24 E26 E27 E28 X29 X32 X33 X35 X36 X37 X38).
Qed.
Theorem timed_ready_fin input ctxt s0 k lower(fin:state 64 HostMemory.HostMemory) child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->lower<=clock fin ->reached Qz1d.entry_call start Qz34d.finish_body fin ->
active_child fin child ->frame_record child ->rollback_ready fin child.
Proof.
intros D start Layout Late Hit Ev Fc.
destruct(proj1(finish_entry_from_head input ctxt s0 k lower fin child D Layout Hit Late Ev))as(hp & a & b & _ & (Ac & St & A20 & S52 & AR & SR & Ap1 & Ap2 & Ap3)).
right;exists heap_limit,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(truncate_row_heap_limit _ _ _ AR)(conj(truncate_row_heap_limit _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n heap_limit)with scratchStart;destruct Fc as(L & _);lia.
Qed.
End Qz2ff8.

Module Qz2ff9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz3 Qz5 Qz1 Qz2bf Qz2a5 Qz2b8 Qz90 Qz9df Qzd89 Qz39b Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz251 Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Import Parameters.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz2b7 Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedb.
Import Qz464 Qzfc4 Qz4f8 Qz1a8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc9 Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb9 Qzf9e.
Import Qzfcc SiteEm Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qzfb8 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3 Qz1a4 Qza4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz100b Qz4b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100a.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import Qz5 Qz7e Qz2b7 Qz19d Qz2b8 ProtectedGlobal.
Import SourceSemantics.
Import asm.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz131 Qzdb Qz90.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz4f0 Qz4f2 Qz2b0.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import panSem.
Import SourceSemantics Parameters.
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

Import Qzdd6 Qz93 Qz17e Qz196 Qz1686 Qz45.

Import Qz400 Qz401 Qz436.
Import Qz16f4.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz3a5 Qz16f2 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qzefc Qzf80 Qzf11 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz16e9 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz161f Qz1614.
Import Qz16f0.
Import Qz9fd Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz15b9 Qz1604 Qz15c4 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7.
Import Qz1720 Qzdee Qze15 Qzdeb.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz17b6 Qz1735.

Import Qz16db.
Import Qzed9 Qzeda Qz4f8 Qz4f4 Qzed3.
Import Qz1009.
Import Qz945 Qz12dd Qz65a Qz659 Qz13ac Qz16b2 Qz352 Qz347.
Import Qz1242 Qz1240.
Import Qzdff Qze00 Qz17b8 Qz466.
Import Qz1233 Qz195d.
Import Qz1733 Qz17b7 Qz17ba Qz17bb Qz191f Qz13e8 Qze5f Qzd57 Qz260 ProtectedGlobal Qzd62 Qz183.
Import Qz195c Qz196c Qz196b Qz177c Qz153 Qzd7e Qzdbc Qz843 Qz195f Qz196d Qz196e Qz1709 Qz1964.
Import Qz29f Qz191 Qz1c27 Qz1247.
Import Qz1c2a Qz1c28 Qz151 Qz44f Qz3e Qz1c29 Qz16dc.
Import Qz2a5 Qzd89 Qzd8d.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz100a Qz2b8 Qz101c Qz8d9.
Import Qz1d Qz3 Qz5 Qz17 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz9d3 Qz1c6 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Import Qz2f0 Qz1969 Qz2020 Qz195b Qz1959 Qz2bf Qz2b7 Qzed4 Qzee1 Qz123d Qz12c7 Qz17b9 Qz1912 Qz195a Qz1958 Qz1957 Qz2ff Qz31f Qz461 Qz45f Qz1965 Qzdf8.

Import Qz1964 Qz1b3a Qz202a Qz202b Qz1960 Qz1709 Qz945.
Import Qz1b3b Qz1b3f.
Import Qz195e Qz13cd Qz17b9 Qz1233.
Import Qz16b2 Qz13cc Qz2cb.

Import Qz202d Qz1ea0 Qz1959 Qz347.
Import Qzed3 Qz4f8 Qz17bb.



Import Qz1ea1 Qz1c80 Qz120d Qzedb Qzed7 Qz2b2 Qz1197 Qz50.
Import Qz96 Qz52 Qz72.
Import Qz1e9f.
Import Qz4eb.


Import Qz4c Qz8c Qz1b Qzc Qz10 Qz15f Qz172 Qz2a5 Qz3e Qz4d.
Import Qz11 Qz11ef Qz95d Qz15e Qz8f Qz16f.
Import Qz11f2 Qz324 Qz170 Qz1a7 Qz120f Qz47c Qz485 Qz18a.
Import Qz613 Qz131 Qz29f.
Import Qz1c81.
Import Qz1c7e.
Import Qz1210 Qz1c82 Qz2030 Qz484 Qz1918.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz5f Qz63 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1242 Qz124f Qz1243 Qz1244 Qz13a5.
Import Qz16ae Qz16af Qz1245 Qz16a2 Qz16a3 Qz16a4 LinDom LinRel Qz16a7 Qz3ac Qzcb0 Qz16b0.
Import Qz202f Qz16b1.
Import Qz1e9e Qz195c Qz151 Qz2be Qz1 Qzd9 Qzd8a Qz46 Qze5 Qz2e4 Qzdb Qz100d Qz2019 Qz7e Qz17 Qz3 Qz5 Qz1a3 Qz2ff Qz843 Qzd91 Qz152 Qz487 ProtectedGlobal.
Import Qz39b.
Import Qz201a Qz1217 Qz113c.
Import Qz2033 Qz2034 Qz2035 Qz2036.
Import Qz201e Qz2037 Qz2038 Qz1c2b Qz1c51.
Import Qz2039 Qz203a Qz47e Qz47f.
Import Qz2f9 Qz203b Qz203d Qz2bc Qz1adc Qz1ae6.
Import Qz203e Qz202c Qz202e Qz1ea2.
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.


Import Qz2f0 Qz7f Qz4b.
Import Qz203f Qz13c6 Qzdf8 Qz45f Qz1a6d.
Import Qz1e86 Qz162 Qz1e87 Qz1e89 Qz1ecb Qz1e3b Qz2040.
Import Qz13bd Qz2043 Qz4ac Qz9ff.
Import Qz2044 Qz2046 Qzf4e Qz201d Qz34d Qz2031.
Import ffi.
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Import Qz481.
Import Qz482 Qz484 Qz48c.
Import Qz19d Qz960 Qz487.
Import Qz2047 Qz1a6f Qz961 Qz17 Qze5 Qz2c1 Qz2e3 Qz1c8 Qz2cd Qz3e Qz7f Qz4c Qz19 Qzdb Qz485 Qz44f.
Import Qz1247 Qz16f1 Qz34d Qz2048 Qz94b Qz16db Qz7.
Import Qz2f5 Qz204a Qz3c.
Import Qz100d Qz1b.
Open Scope N_scope.

Lemma bd_false_contra(P:Prop){d:Decision P}:P ->bool_decide P=false ->False.
Proof. intros H E;rewrite(proj2(bool_decide_spec P)H)in E;discriminate E. Qed.

(* Each lexical step: the parent's run continues from (or returns) the child's result, so its final clock is no larger. *)
Lemma child_tail_clock {F} p(s:state 64 F) q u:lchild p s q u ->
forall rp zp rq zq,evaluate(p,s)=(rp,zp) ->evaluate(q,u)=(rq,zq) ->clock zp<=clock zq.
Proof.
intros C rp zp rq zq Ep Eq;destruct C.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep.
destruct(bool_decide _)eqn:B in Ep;[|exfalso;refine(bd_false_contra _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
destruct(evaluate(p,_))as[r1 t1]eqn:E1 in Ep.
assert(Same:(r1,t1)=(rq,zq))by(rewrite <-E1,<-Eq;reflexivity);injection Same as -> ->.
injection Ep as _ <-;apply N.eq_le_incl;reflexivity.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite fix_clock_evaluate,Eq in Ep.
destruct rq;[injection Ep as _ <-;apply N.le_refl|exact(evaluate_clock _ _ _ _ Ep)].
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite fix_clock_evaluate,H,Eq in Ep.
injection Ep as _ <-;apply N.le_refl.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep.
cbv beta iota delta[ValWord]in Ep.
destruct(negb(bool_decide(w=n2w 0)))in Ep,Eq;rewrite Eq in Ep;injection Ep as _ <-;apply N.le_refl.
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep;cbv beta iota delta[ValWord]in Ep.
destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|cbn[negb]in Ep].
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,Eq in Ep.
destruct rq as[r0|];[destruct r0|];try(injection Ep as _ <-;apply N.le_refl);exact(evaluate_clock _ _ _ _ Ep).
- rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite H in Ep;cbv beta iota delta[ValWord]in Ep.
destruct(bool_decide(w=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|cbn[negb]in Ep].
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H2 in Ep.
destruct H3 as[-> | ->];rewrite Eq in Ep;injection Ep as _ <-;apply N.le_refl.
- destruct H as(vs & A & L & Ck).
rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite A,L in Ep.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H0 in Ep.
destruct(bool_decide(tag=tag))eqn:B in Ep;[|exfalso;refine(bd_false_contra _ _ B);first[assumption|reflexivity|(symmetry;assumption)]].
rewrite H1 in Ep;rewrite H3 in Ep.
destruct(bool_decide(shape_of exn=sh))eqn:B2 in Ep;[|exfalso;refine(bd_false_contra _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep;rewrite Eq in Ep;injection Ep as _ <-;apply N.le_refl.
- destruct H as(vs & A & L & Ck).
rewrite evaluate_eqn in Ep;cbn[evaluate_body]in Ep;rewrite A,L in Ep.
destruct(clock s=?0)eqn:Z;[apply N.eqb_eq in Z;contradiction|].
rewrite fix_clock_evaluate,H0 in Ep.
destruct(bool_decide(shape_of val=sh))eqn:B1 in Ep;[|exfalso;refine(bd_false_contra _ _ B1);first[assumption|reflexivity|(symmetry;assumption)]].
destruct(bool_decide(shape_of val=rt))eqn:B2 in Ep;[|exfalso;refine(bd_false_contra _ _ B2);first[assumption|reflexivity|(symmetry;assumption)]].
cbn[andb]in Ep.
destruct(evaluate(q,_))as[r1 t1]eqn:E1 in Ep.
assert(Same:(r1,t1)=(rq,zq))by(rewrite <-E1,<-Eq;reflexivity);injection Same as -> ->.
injection Ep as _ <-;apply N.eq_le_incl;reflexivity.
Qed.

(* Along any lexical reach path, the root run's final clock is at most the clock after any reached sub-run. *)
Theorem lreach_tail_clock {F} root(s:state 64 F) q u:lreach root s q u ->
forall r z rq zq,evaluate(root,s)=(r,z) ->evaluate(q,u)=(rq,zq) ->clock z<=clock zq.
Proof.
intros R;induction R as[|p0 s0 q0 u0 R IH C];intros r0 z rq zq Er Eq.
- rewrite Er in Eq;injection Eq as _ <-;apply N.le_refl.
- destruct(evaluate(p0,s0))as[rp zp]eqn:Ep.
pose proof(IH r0 z rp zp Er eq_refl)as A1.
pose proof(child_tail_clock _ _ _ _ C _ _ _ _ Ep Eq)as A2.
lia.
Qed.
End Qz2ff9.

Module Qz2ffa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d Qz3 Qz5 Qz17 Qz2b2 Qzdb Qz9e0 Qz9df Qz9e1 Qzd8a Qz322 Qz2a3 Qz7e Qz19d Qz1a3 Qz9d3 Qz1c6 Qz2c4 Qzc Qz10 Qzf Qz4ab Qz2e4 Qzd8c Qz94f Qz50 Qz2a0 Qz8c Qz1a2 Qz1.
Import Qzd6b.
Import Qzf00 Qz1bf Qzedd Qzed6 Qze5 Qz46 Qz2ff Qz45a Qz1c2 Qz1c5 Qz457 Qz3c Qzf01 Qz51 Qz90 Qzed7.
Import Parameters.
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qz320 Qz46b Qz34f Qz5f2 Qzf43.
Import Qzf44.
Import Qz31f Qz2f4 Qz4be Qz4d1 Qzf45 Qz34d Qz34e Qzf46 Qz516.
Import Qzf47 Qzf48 Qzefc Qze5e.
Import Qz455 Qz1c1 Qz1c2.
Import Qzf4e Qzf4b Qz65a Qz659 Qz5f7 Qzf4c Qz2f5 Qz352.
Import Qz13a2 Qz48c Qz44f Qz1c8 Qzdf8 Qzf4d.
Import SourceSemantics.
Import Qzf4d Qz865 Qz869 Qz442 Qz22 Qz437 Qz60f.

Import lemmas.
Import asm.
Import Qz1e9e Qz1c51 Qz1e9f Qz1ea0 Qz100d Qz1c81 Qz100e Qz1c80 Qz101c Qz151 Qz44f Qz2be Qz47f Qz487 Qz2bc Qz485 Qz120d Qzd9 Qzd8a Qz31f Qzedb Qzed7 Qzef9 Qz2b2 Qz7e Qz324 Qz2ff Qz1a3 Qz29f Qz843 Qz1197.
Import Qz1ea1 Qzefc Qz1709 Qz1963 Qzf4b Qz1aca Qz479 Qze1d Qz9fd Qzdeb.
Import Qz1425 Qzf31.
Import Qz1 Qz63 Qzc Qz10 Qz160 Qz170 Qz17 Qz7d Qz107 Qz153 Qzdb.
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
Import Qz525 Qz52c Qz52b Qz16c.
Import Qz15a Qz533 Qz51c.
Import Qz9fa Qz9fb Qz9f8 Qz9f9 Qz9f7.
Import alignment.
Import Qz9fd Qz9fe Qzd6c Qzdee Qz9fa Qz599 Qze04 Qzded Qzc30.
Import Qzd7b Qz543 Qz564 Qz538 Qze05 Qze06 Qze07 Qz9f8 Qze09 Qz544 Qz328 Qzdeb Qze0f Qz53e.
Import Qze10 Qze17 Qze14 Qze0a.
Import Qze18 Qz161 Qz52c.
Import Qze19 Qze1a Qze1d Qze15.
Import Qze1e Qz562.
Import Qze3d Qze39 Qze3c Qz66e Qz66d Qz679.
Import Qze44 Qze48 Qz67b Qz5c5 Qze1f.
Import Qze52 Qze53 Qze20 Qze55 Qzdea Qze49.
Import Qzdec.
Import Qze56 Qze57 Qz843.
Import Qze58.
Import Qzf10 Qz1ea2 Qzf4e Qzefc.
Import Qz3 Qz5 Qz1 Qz90 Qz9df Qzd89 Qz39b Qze5 Qzd8a Qzd8d Qz251 Qz2a3 Qz1c5 Qz7e Qz50.
Import Qzd6b Qzd77 Qzde9 Qz17 ProtectedGlobal Qz2b7 Qz162 Qz1a3.
Import Qze5f Qz2d9.
Import Qz7f Qzed3 Qz4f4 Qz4eb Qzdb Qz46.
Import Qzed4 Qzed6 Qzdff Qz1a2 Qz461 Qz31f Qzdf8 Qzdfe Qz2ff Qz106 Qze2 Qz19d.
Import Qzed7 Qz2df Qz2b2 Qz1bf Qzed2 Qz10 Qzc Qz45f Qz51.
Import Qzede Qzedb.
Import Qz464 Qzfc4 Qz4f8 Qz1a8 Qz4fa Qzedf Qzdef Qz2bf Qz2b8 Qz2a5 Qzedd Qzed8 Qzf21 Qz4ac Qz64 Qz152 Qz2e4 Qzfd0 RunInvCont Qzfc9 Qzfbb Qzfba Qzfa6 Qzfac Qzf95 Qzfb9 Qzf9e.
Import Qzfcc SiteEm Qzfd1 Qzfd2 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qzfb8 Qz2f5 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz941 CoreSites3 Qz1a4 Qza4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz100b Qz4b Qz5f Qz63 Qz2f9 Qz100c Qz93e Qz4bf Qz100a.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import Qz7e Qz19d Qz2b8 ProtectedGlobal.
Import Qz3 Qz5 Qz1 Qz49 Qz7f Qz63 Qze4 Qz8c Qz196 Qzd7 Qza8 Qz131 Qzdb Qz90.
Import Qz197.
Import Qz48 Qz3e Qz150.
Import Qz198 Qz4d Qz4c Qzd8 Qz14e Qz58 Qz199 Qze5 Qz64.
Import Qz19a Qze2 Qz122.
Import MessageFields Qz4a Qz46 Qz3c.
Import Qz258 Qz172.
Import Qz51 Qz2b4 Qz17 Qz2a6.
Import Qz2b2 Qz2b9 Qz2ec.
Import Qz2ee Qz1c1 Qz50 Qz2f1 Qz2e3 Qz2cd.
Import Qz4dd Qz4e0 Qz264 Qz2df.
Import Qz13e.
Import Qz4e3 Qz4e2 Qz4e4 Qz4e5 Qz2ce.
Import Qz4e9 Qz1a8 Qz46d Qz4e1 Qz46e Qz2e4 Qz124 Qz24f Qz1a0 Qz52 Qz126 Qz152.
Import Qz4eb Qz4ec.
Import Qz4ed.
Import Qz4f0 Qz4f2 Qz2b0.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import panSem.
Import SourceSemantics Parameters.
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

Import Qzdd6 Qz93 Qz17e Qz196 Qz1686 Qz45.

Import Qz400 Qz401 Qz436.
Import Qz16f4.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz3a5 Qz16f2 Qzdfe Qz6b7.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz16e9 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz15f0 Qz161f Qz1614.
Import Qz16f0.
Import Qz9fd Qzd68 Qzd64 Qzd63 Qzdea.
Import Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz684 Qz6ae Qzd6c.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz15b9 Qz1604 Qz15c4 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76 Qz67b.
Import Qz1719 Qz1618.
Import Qz171b.
Import Qzc30 Qze55 Qze58.
Import Qz171d.
Import Qz1718 Qz15fe Qz1617 Qze20.


Import Qz1721 Qz171f Qzd66.
Import Qz1722.
Import Qz1723 Qz171c Qz161d.
Import Qz1615 Qz1612 Qz1623.
Import Qz1727 Qz1728.
Import Qz171a Qz171e Qz679.
Import Qz172a Qzdd9 Qz164f.
Import Qz172b Qz172d Qz1418 Qzdd7.
Import Qz1720 Qzdee Qze15 Qzdeb.
Import Qz172e Qz1729 Qz1725 Qz1724 Qz15e6.
Import Qz6b1 Qz6b0 Qz681 Qz889 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1731 Qz1684 Qz16f1 Qz1712.
Import Qz17b6 Qz1735.

Import Qz16db.
Import Qzed9 Qzeda Qz4f8 Qz4f4 Qzed3.
Import Qz1009.
Import Qz945 Qz12dd Qz65a Qz659 Qz13ac Qz16b2 Qz352 Qz347.
Import Qz1242 Qz1240.
Import Qzdff Qze00 Qz17b8 Qz466 Qz1d.
Import Qz1233 Qz195d.
Import Qz1733 Qz17b7 Qz17ba Qz17bb Qz191f Qz2b2 Qz19d Qz17 Qz13e8 Qze5f Qzd57 Qz260 ProtectedGlobal Qzd6b Qzd62 Qz183.
Import Qz195c Qz196c Qz196b Qz177c Qz153 Qzd7e Qzdbc Qz843 Qz195f Qz196d Qz196e Qz1709 Qz1964.
Import Qz29f Qz191 Qz1c27 Qz1247.
Import Qz1c2a Qz1c28 Qz151 Qz44f Qz3e Qz1c29 Qz16dc.
Import Qz3 Qz5 Qz1 Qz2a5 Qz90 Qz9df Qzd89 Qze5 Qz46 Qzdb Qzd8a Qzd8d Qz2a3 Qz1bf Qz1c5 Qz7e Qz50.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 Qz943 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz5f Qz63 Qz2f9 Qz93e Qz4bf Qz100d Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz152 Qz2e4 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz39b Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz2a0 Qz100a Qz2b8 Qz101c Qz8d9.
Import Qz456 Qz455 Qzf3f Qzf3a Qz1a3 Qz454 Qz25f Qz1b Qz44c Qz251 Qz453 Qz2c3 Qzf40 Qz7f.
Import Qz1775 Qzf41 Qz2f5.
Import Qz321 Qz49 Qz34d Qz45b Qz458 Qzfc.
Import Qz18a4 Qz18a9 Qzf0b Qzde9 Qz162 Qz4b Qz9ff.
Import Qz2f0 Qz1969 Qz2020 Qz195b Qz1959 Qz2bf Qz2b7 Qzed4 Qzee1 Qz123d Qz12c7 Qz17b9 Qz1912 Qz195a Qz1958 Qz1957 Qz2ff Qz31f Qz461 Qz45f Qz1965 Qzdf8.

Import Qz1964 Qz1b3a Qz202a Qz202b Qz1960 Qz1709 Qz945.
Import Qz1b3b Qz1b3f.
Import Qz195e Qz13cd Qz17b9 Qz1233.
Import Qz16b2 Qz13cc Qz2cb.

Import Qz202d Qz1ea0 Qz1959 Qz347.
Import Qzed3 Qz4f8 Qz17bb.



Import Qz1ea1 Qz1c80 Qz44f Qz120d Qzedb Qzed7 Qzef9 Qz2b2 Qz1197 Qz50.
Import Qz96 Qz52 Qz72.
Import Qz1e9f.
Import Qz4eb.


Import Qz4c Qz8c Qz1b Qzc Qz10 Qz15f Qz172 Qz2a5 Qz3e Qz4d.
Import Qz11 Qz11ef Qz95d Qz15e Qz8f Qz16f.
Import Qz11f2 Qz324 Qz170 Qz1a7 Qz120f Qz47c Qz485 Qz18a.
Import Qz613 Qz131 Qz29f.
Import Qz1c81.
Import Qz1c7e.
Import Qz1210 Qz1c82 Qz2030 Qz484 Qz1918.
Import SiteEm Qzfd1 Qzfce Qz441 Qz440 Qz444 Qzee9 Qz2f4 Qz942 Qzfd3 PlacedSites Qzef5 HandlerFam3 Qzef4 Qzfd4 Qzfc5 CoreSites2 Qzfa0 Qzfc0 Qzee1 Qzee5 Qzee4 Qz1be Qzfc6 Qzfc7 Qz944 Qz45b Qz5f Qz63 Qz4bf Qzfb2 Qzfb1 Qz11f Qzfa8 Qz1a6 Qz1a8 Qz106 Qz464 Qzfba Qzfbb Qzfb8 Qzfb9 Qz1a2 Qz51 Qzf9c Qze4 Qze2 Qzf9b Qzfa6 Qz941 Qz64 Qz100e Qz1016 Qz1017 Qz1018 Qz101a Qz3fe Qz3fc Qz3fa Qz7 Qz101b Qzfbc Qz1015 Qz1a4 Qza4 Qz100b Qz100c Qzfd2 Qzfcc CoreSites3 Qz49 Qz2a0 Qz100a Qz2b8 Qz101c Qz2b7 Qz8d9 Qz123d Qz123e Qz123f Qz93e Qz943 Qz1240 Qz1242 Qz124f Qz1243 Qz1244 Qz13a5.
Import Qz16ae Qz16af Qz1245 Qz16a2 Qz16a3 Qz16a4 LinDom LinRel Qz16a7 Qz3ac Qzcb0 Qz16b0.
Import Qz202f Qz16b1.
Import Qz1e9e Qz195c Qz151 Qz2be Qz1 Qzd9 Qzd8a Qz46 Qze5 Qz2e4 Qzdb Qz100d Qz2019 Qz7e Qz17 Qz3 Qz5 Qz31f Qz1a3 Qz2ff Qz843 Qzd91 Qz152 Qz487 Qz2f5 ProtectedGlobal Qz352.
Import Qz39b.
Import Qz201a Qz1217 Qz113c.
Import Qz2033 Qz2034 Qz2035 Qz2036.
Import Qz201e Qz2037 Qz2038 Qz1c2b Qz1c51.
Import Qz2039 Qz203a Qz47e Qz47f.
Import Qz2f9 Qz203b Qz203d Qz2bc Qz1adc Qz1ae6.
Import Qz203e Qz202c Qz202e Qz1ea2.

Import Qz2f0 Qz7f Qz4b.
Import Qz203f Qz13c6 Qzdf8 Qz45f Qz1a6d.
Import Qz1e86 Qz162 Qz1e87 Qz1e89 Qz1ecb Qz1e3b Qz2040.
Import Qz13bd Qz2043 Qz4ac Qz9ff.
Import Qz2044 Qz2046 Qzf4e Qz201d Qz34d Qz2031.
Import ffi.
Import Qz3 Qz5 Qz1a3 Qz7e Qz480 Qz45.
Import Qz481.
Import Qz482 Qz484 Qz48c.
Import Qz19d Qz960 Qz487.
Import Qz2047 Qz1a6f Qz961 Qz17 Qze5 Qz2c1 Qz2e3 Qz1c8 Qz2cd Qz3e Qz7f Qz4c Qz19 Qzdb Qz485 Qz44f.
Import Qz1247 Qz16f1 Qz34d Qz2048 Qz94b Qz16db Qz7.
Import Qz2f5 Qz204a Qz3c.
Import Qz100d Qz1b.
Import Qz2ff9 Qz1ea2 Qzf4e Qzefc Qzf10.
Open Scope N_scope.

(* The child local at a lexically reached creation prefix state is the entry's current frame. *)
Lemma prefix_child {F}(e sn:state 64 F):lreach(function_body guestFn_finish_child)e creation_finish_prefix sn ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev").
Proof.
intros R.
pose proof(Qz100d.lr0(function_body guestFn_finish_child)e)as P.
unfold function_body in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(function_body guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E & _)|[Rl|(w & _ & _ & Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,creation_finish_prefix<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(lreach_self _ _ _ NW Rl)as ->.
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- exfalso;refine(no_reach_sz _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.

(* rollback_ready after the creation prefix, from the local release/pair facts and the run's clock cutoff. *)
End Qz2ffa.

Module Qz2ffb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.

Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import Qzd8a Qz7e Qz5 Qz3 Qze5 Qz46 Qz17.
Import Qz100d Qz1a3 Qz45b Qzdb Qz2ff Qz50 Qz1d.
Import Qz2b2 Qz1 Qz2f0 Qz162 Qz4b Qz843 Qz151.
Import Qz44f Qz2a3 Qz1c5 Qzedb Qz4ac Qz1c6 Qz2c4.
Import Qzf Qz455 Qz25f Qz2c3 Qz34d Qzfc Qz202c.
Import Qz1c51 Qz47f Qz487 Qz2bc Qzd9 Qz324 Qz201d.
Import Qz22 Qz60f Qz5f2 Qz4be Qz2031 Qz2be Qz1217.
Import Qz113c Qz1ea2 Qz203d Qz1adc Qz1ae6 Qzf43 Qzf47.
Import Qz1c1 Qzf4e Qz2044 Qz2046 Qz18 Qz250 Qz2c1.
Import Qz2048 Qz204b Qz13b3 Qz204c Qz2049 Qz13c1.
Import Qz204d Qz1a81 Qz21ec Qz1a82.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import ffi.
Local Opaque evaluate.
Open Scope N_scope.
Import Qz2ff8 Qz204b Qz204d Qz39b Qz46 Qz2ffa Qz1c6 Qzf Qz5f2 Qz34d Qz1a3 Qz1c51.
Theorem timed_finish_completed_watch input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory) rv child rec parent prev rd cp hp ew base sp cap fp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock t ->reached Qz1d.entry_call start Qz34d.finish_body fin ->
(forall a,parent_watch parent prev a ->scratch_order(w2n a)(globals fin)) ->
evaluate(function_body guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
mapped fin ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
memory fin rec=Word parent ->gas_cell fin rec 0=panSem.Word parent ->
frame_record child ->frame_record parent ->w2n child+280<=w2n prev ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->
placed_stack fin parent ->
gas_cell fin parent 144=panSem.Word rd ->gas_cell fin parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->
heap_ptr_at fin hp ->w2n hp<=scratchStart ->FLOOKUP(globals fin)(strlit "evm_empty")=Some(ValWord ew) ->
gas_cell fin parent 8=panSem.Word base ->gas_cell fin parent 16=panSem.Word sp ->gas_cell fin parent 232=panSem.Word cap ->
w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n parent ->(w2n base+32*w2n cap<=w2n prev \/w2n prev+104<=w2n base) ->
(0<w2n(load_table(memory fin)rec 80) ->scratchStart<=w2n(load_table(memory fin)parent 24) /\
w2n(load_table(memory fin)parent 24)+w2n(load_table(memory fin)rec 72)<dimword 64) ->
holds(suspended_output parent rec)(memory fin) ->placed_frame_buffer fin parent ->
FLOOKUP(globals fin)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n prev ->
(forall ds arm s len,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
memory ds=memory fin ->active_child ds parent ->
(arm=failed_message_arm \/ arm=returned_message_arm) ->evaluate(arm,ds)=(None,s) ->
lreach(function_body guestFn_finish_child)fin cleanup_copy s ->
eval s(child_gas_load 128)=Some(ValWord len) ->0<w2n len ->0<w2n(load_table(memory fin)rec 80) ->
gas_cell s parent 24=gas_cell ds parent 24) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(rollback_child_call,ds)=(None,a) ->parent_fields ds a parent) ->
(forall ds a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->memory ds=memory fin ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart) ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell fin parent 16) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(rollback_child_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
(forall ds v a,lreach(function_body guestFn_finish_child)fin finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->
rollback_ready fin child ->
(forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child) ->
(forall x args body ls rt,lreach(function_body guestFn_finish_child)fin incorporate_success_call x ->
Qz7e.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
owned_merge_log(set_locals ls(dec_clock x))parent(incorp_watch parent prev) /\repayment_union_sites x(incorp_watch parent prev)) ->
watch_kept fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Time Site Order Run M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB.
destruct(finish_completed_split fin t rv Run)as(sn & mid & u & Psn & Msn & Gsn & Fsn & Csn & Pre & Pmid & Rest & Mt & Ct & Gt).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(Wmid:watch_kept fin mid parent prev).
{ destruct(classic(has_word sn(strlit "kind")(n2w 2)))as[K|NK].
- assert(Csn':code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite Fsn;exact(proj1 M)).
split.
+ intros a A;pose proof(proj1(watch_at_or_above_prev parent prev a FrP Gp A))as Up.
pose proof(Order a A)as Oa;rewrite <-Gsn in Oa.
assert(Child:has_word sn(strlit "child")child)by(unfold has_word;rewrite Csn;exact Ev).
destruct(creation_kept_from_heads input ctxt s0 k lower fin sn mid child rec D Layout Site Ev Cur Rlo FrC
(lreach_reached _ _ _ _ Psn)Fsn Child K Pre ltac:(lia))as(_ & KeepMid & _).
rewrite(KeepMid a ltac:(lia) ltac:(right;lia)),Msn;reflexivity.
+ exists ew;rewrite(creation_empty_kept sn mid None Csn' Pre),Gsn;exact Emp.
- pose proof(noncreation_finish_skip sn mid NK Pre)as ->.
split;[intros a A;rewrite Msn;reflexivity|exists ew;rewrite Gsn;exact Emp]. }
pose proof(suffix_watch_final fin child rec parent prev rd cp hp ew base sp cap fp M Ev Cur Mp Word FrC FrP Gc Gp Low Placed R144 R216 Old Hp Hpl Emp B0 S0 C0 Room Lim Below Side Fits Sus Buf Fpe FpP Keep Roll Merge Creation CRoll CMerge ReadyFin ReadyC IncCB)as SW.
destruct(SW mid _ u Pmid Wmid Rest Logic.I)as(Wu & (ew' & Eu)).
split;[intros a A;rewrite Mt;exact(Wu a A)|exists ew';rewrite Gt;exact Eu].
Qed.
Lemma timed_finish_completed_from_facts input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory) rv child rec parent prev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock t ->reached Qz1d.entry_call start Qz34d.finish_body fin ->
finish_entry_facts fin child rec parent prev ->
evaluate(function_body guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->watch_kept fin t parent prev.
Proof.
intros D start Layout Rlo Rch U P Low Reach (rd & cp & hp & ew & base & sp & cap & fp & H0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26 & H27 & H28 & H29 & H30 & H31 & H32 & H33 & H34 & H35 & H36 & H37 & H38) Run.
exact(timed_finish_completed_watch input ctxt s0 k lower fin t rv child rec parent prev rd cp hp ew base sp cap fp D Layout Rlo Rch U P Low Reach H0 Run H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38).
Qed.
Theorem timed_finish_parent_globals input ctxt s0 k lower(fin t:state 64 HostMemory.HostMemory) rv child rec parent prev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock t ->reached Qz1d.entry_call start Qz34d.finish_body fin ->mapped fin ->
active_child fin child ->frame_record child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->
gas_cell fin rec 0=panSem.Word parent ->gas_cell fin rec 8=panSem.Word prev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->scratch_order(w2n(rec+n2w 8)%w)(globals fin) ->
evaluate(function_body guestFn_finish_child,fin)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "ev")=Some(ValWord parent) /\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord prev).
Proof.
intros D start Layout U P Low Reach M Act Fc Cur P0 P8 Rlo Rhi Ord Run.
destruct(finish_parent_split fin t rv rec parent Cur P0 Run)
as(sn & mid & u & Psn & Msn & Gsn & Fsn & Csn & Pre & Pmid & Rest & Mt & Ct & Gt & Hr & Hp).
assert(Csn':code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite Fsn;exact(proj1 M)).
assert(Cm:code mid=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pre)Csn').
assert(Rm:has_word mid(strlit "rec")rec)by(unfold has_word;rewrite(frame_slot_sound(strlit "rec")creation_finish_prefix eq_refl _ _ _ Pre I);exact Hr).
assert(Pm:has_word mid(strlit "parent")parent)by(unfold has_word;rewrite(frame_slot_sound(strlit "parent")creation_finish_prefix eq_refl _ _ _ Pre I);exact Hp).
pose proof(evaluate_clock _ _ _ _ Rest)as Ck.
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct Fc as(FcL & FcH & FcA).
assert(Mid:gas_cell mid rec 8=panSem.Word prev).
{ destruct(classic(has_word sn(strlit "kind")(n2w 2)))as[K2|NK].
- assert(Ord':scratch_order(w2n(rec+n2w 8)%w)(globals sn))by(rewrite Gsn;exact Ord).
assert(Child:has_word sn(strlit "child")child)by(unfold has_word;rewrite Csn;exact Act).
destruct(creation_kept_from_heads input ctxt s0 k lower fin sn mid child rec D Layout Reach Act Cur Rlo
(conj FcL(conj FcH FcA))(lreach_reached _ _ _ _ Psn)Fsn Child K2 Pre ltac:(lia))as(_ & KeepMid & _).
assert(Off:w2n(rec+n2w 8)%w=w2n rec+8)by(apply frame_slot_offset;lia).
unfold gas_cell;rewrite(KeepMid (rec+n2w 8)%w ltac:(lia) ltac:(left;lia)),Msn;exact P8.
- pose proof(noncreation_finish_skip sn mid NK Pre)as ->.
unfold gas_cell;rewrite Msn;exact P8. }
destruct(rest_parent_globals mid u rec parent prev rv Cm Rm Pm Mid Rest)as(Ev & Cu).
rewrite Gt;exact(conj Ev Cu).
Qed.
Theorem timed_clean_arm_watch input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory) j child rec parent prev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cleanup_step(dec_clock x)y j ->lower<=clock y ->
frame_record parent ->w2n prev+104<=w2n parent ->scratchStart<=w2n prev ->scratchStart<=w2n rec ->w2n rec+104<=scratchEnd ->
gas_cell(dec_clock x)rec 8=panSem.Word prev ->w2n rec+104<=w2n child ->scratch_order(w2n(rec+n2w 8)%w)(globals(dec_clock x)) ->
(forall mid ep en r z,reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame(dec_clock x) ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->evaluate(Qz455.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
reached Qz1d.entry_call start Qz34d.finish_body en ->state_frame en=state_frame ep ->
evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
finish_entry_facts en child rec parent prev /\finish_push_room en /\
(forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell en parent 16 /\gas_cell mid parent 232=gas_cell en parent 232 /\gas_cell mid parent 8=gas_cell en parent 8)) ->
(forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\empty_word y /\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory x)rec 56)) /\active_child y parent /\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(load_table(memory x)rec 48)) /\
exists en z rv,evaluate(function_body guestFn_finish_child,en)=(Some(panSem.Return rv),z) /\state_frame y=state_frame z /\
finish_entry_facts en child rec parent prev /\(forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell en parent 16 /\gas_cell mid parent 232=gas_cell en parent 232 /\gas_cell mid parent 8=gas_cell en parent 8) /\
(forall a,w2n heap_limit<=w2n a ->memory en a=memory(dec_clock x)a).
Proof.
intros D start Layout U P H Pre On Run Ony Step Low FrP Gp Sc Rlo Rhi P8x Rch Ord8 Shared.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Loop:reached Qz1d.entry_call start frame_loop x)by exact(reached_trans _ _ _ _ _ _ H(buffer_prefix_reached head x Pre)).
destruct(frame_loop_enter x On)as(w & G & Pos & Cl).
assert(Iter:reached Qz1d.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:driver_active y)by(destruct(frame_loop_enter y Ony)as(w' & G' & Pos' & _);exists w';split;assumption).
destruct(continuing_epilogue_trace_timed(dec_clock x)y j(proj1 Mx)Run Act Step)
as(mid & ep & en & AtMid & Frame & Sel & Epi & Route & Edge & Visit & Before & Out).
assert(Ven:reached Qz1d.entry_call start Qz34d.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
pose proof(path_mapped _ _ _ _ M Ven)as Men.
destruct Out as[(rv & z & FRun & Fz & Cz)|(exn & z & Raised & _ & Ck)];
[|exfalso;assert(Lz:lower<=clock z)by lia;destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before Raised eq_refl Lz)as(_ & Room & _);
exact(finish_with_room_cannot_throw en z exn Men Room Raised)].
assert(Lz:lower<=clock z)by lia.
destruct(Shared mid ep en _ z AtMid Frame Sel Epi Route Edge Ven Before FRun I Lz)as(EF & _ & Cr8).
destruct(timed_finish_completed_from_facts input ctxt s0 k lower en z rv child rec parent prev D Layout Rlo Rch U P Lz Ven EF FRun)as(Wz & (ew & Ez)).
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))
by(destruct EF as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cu & _);exact Cu).
destruct(finish_frame_ptr en z rec rv(proj1 Men)CurEn FRun)as(Fz3 & Fz4).
assert(M56:memory en(rec+n2w 56)%w=memory(dec_clock x)(rec+n2w 56)%w).
{ apply(timed_epilogue_high_at_prefix input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;change(w2n heap_limit)with scratchStart;lia. }
assert(M48:memory en(rec+n2w 48)%w=memory(dec_clock x)(rec+n2w 48)%w).
{ apply(timed_epilogue_high_at_prefix input ctxt s0 k lower head x _ en _ D Layout Late H Pre On Iter Route Edge).
assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;change(w2n heap_limit)with scratchStart;lia. }
assert(Rsp:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord(load_table(memory x)rec 48))).
{ change(FLOOKUP(globals(state_frame y))(strlit "scratch_ptr")=Some(ValWord(load_table(memory x)rec 48)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord(load_table(memory x)rec 48)));rewrite Fz4;unfold load_table;rewrite M48;reflexivity. }
assert(R3:FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory x)rec 56))).
{ change(FLOOKUP(globals(state_frame y))(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory x)rec 56)));rewrite Fz.
change(FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory x)rec 56)));rewrite Fz3;unfold load_table;rewrite M56;reflexivity. }
assert(Hi:forall a,w2n heap_limit<=w2n a ->memory en a=memory(dec_clock x)a)
by(intros a Ha;exact(timed_epilogue_high_at_prefix input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge Ha)).
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(P8en:gas_cell en rec 8=panSem.Word prev).
{ assert(H8:w2n heap_limit<=w2n(rec+n2w 8)%w)by(rewrite frame_slot_offset by lia;change(w2n heap_limit)with scratchStart;lia).
unfold gas_cell;rewrite(Hi _ H8);exact P8x. }
assert(OrdEn:scratch_order(w2n(rec+n2w 8)%w)(globals en)).
{ unfold scratch_order;rewrite(finish_entry_cursor_key _ _(strlit "scratch_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit).
rewrite(finish_entry_cursor_key _ _(strlit "frame_mem_ptr")ltac:(cbn;tauto)(proj1 Mx)Visit);exact Ord8. }
pose proof EF as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EvEn & _ & _ & G0en & FcEn & _).
destruct(timed_finish_parent_globals input ctxt s0 k lower en z rv child rec parent prev D Layout U P Lz Ven Men EvEn FcEn CurEn G0en P8en Rlo Rch OrdEn FRun)as(Evz & Cuz).
assert(R5:active_child y parent)by(unfold active_child;change(FLOOKUP(globals(state_frame y))(strlit "ev")=Some(ValWord parent));rewrite Fz;exact Evz).
assert(R6:FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev))by(change(FLOOKUP(globals(state_frame y))(strlit "cur_cont")=Some(ValWord prev));rewrite Fz;exact Cuz).
split.
- intros a A;pose proof(proj1(watch_at_or_above_prev parent prev a FrP Gp A))as Up.
change(memory(state_frame y)a=memory(dec_clock x)a);rewrite Fz;change(memory z a=memory(dec_clock x)a);rewrite(Wz a A).
apply(timed_epilogue_high_at_prefix input ctxt s0 k lower head x _ en a D Layout Late H Pre On Iter Route Edge).
change(w2n heap_limit)with scratchStart;lia.
- split;[exists ew;change(FLOOKUP(globals(state_frame y))(strlit "evm_empty")=Some(ValWord ew));rewrite Fz;exact Ez|split;[exact R3|split;[exact R5|split;[exact R6|split;[exact Rsp|exact(ex_intro _ en(ex_intro _ z(ex_intro _ rv(conj FRun(conj Fz(conj EF(conj Cr8 Hi)))))))]]]]].
Qed.
End Qz2ffb.

Module Qz2ffc.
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
Import lemmas.
Import asm.
Import alignment.
Import list.
Import alist.
Import extra.
Import finite_map alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.

Import ffi.
Import Qz1d Qz3 Qz5 Qz17 Qze5 Qzdb Qzd8a.
Import Qz7e Qz19d Qz1a3 Qz1c6 Qzf Qz50 Qz1.
Import Qz5f2 Qz34d Qzf4e Qz44f Qz22 Qz60f Qz1c51.
Import Qz100d Qzedb Qz162 Qz4b Qzf10 Qz1ea2 Qz2bf.
Import Qz4ac Qz2f0 Qzfc Qz2ff9 Qz288c Qz2ffa.
Import Qz1a81 Qz21ec Qz1a82.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Open Scope N_scope.
Import Qz2ffa Qz1a3 Qzf4e Qze5.
Theorem timed_ready_creation input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory) r child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall rec,rollback_heads_from start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start Qz34d.finish_body fin ->
evaluate(function_body guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->
active_child fin child ->frame_record child ->
forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc sn mid Lsn Frame Run.
assert(Lmid:lower<=clock mid)by(pose proof(lreach_tail_clock _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Lfin:lower<=clock fin)by(pose proof(evaluate_clock _ _ _ _ RunAll);lia).
pose proof(proj1(finish_entry_from_head input ctxt s0 k lower fin child D Layout Hit Lfin Ev))as R.
pose proof(nested_rows_same_heap fin sn child(f_equal (@memory _ _)Frame)(f_equal (@memaddrs _ _)Frame)(f_equal (@be _ _)Frame)R)as Seed.
assert(NR:nested_child_rows mid child).
{ destruct(classic(has_word sn(strlit "kind")(n2w 2)))as[Kind|Other];[|now rewrite(noncreation_finish_skip sn mid Other Run)].
assert(Child:has_word sn(strlit "child")child)by(unfold has_word;rewrite(prefix_child fin sn Lsn);exact Ev).
exact(proj1(creation_kept_from_heads input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc
(lreach_reached _ _ _ _ Lsn)Frame Child Kind Run Lmid)). }
destruct NR as(hp & a & b & _ & (Ac & St & A20 & S52 & AR & SR & Ap1 & Ap2 & Ap3)).
right;exists heap_limit,a,b;split.
- exact(conj Ac(conj St(conj A20(conj S52(conj(truncate_row_heap_limit _ _ _ AR)(conj(truncate_row_heap_limit _ _ _ SR)(conj Ap1(conj Ap2 Ap3)))))))).
- change(w2n heap_limit)with scratchStart;destruct Fc as(L & _);lia.
Qed.
Theorem timed_creation_callback input ctxt s0 k lower(fin z:state 64 HostMemory.HostMemory) r(child parent prev:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall rec,rollback_heads_from start lower ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec<=w2n child ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start Qz34d.finish_body fin ->
evaluate(function_body guestFn_finish_child,fin)=(r,z) ->lower<=clock z ->
active_child fin child ->frame_record child ->frame_record parent ->w2n child+280<=w2n parent ->placed_stack fin parent ->
return_room fin parent prev ->
forall sn mid,lreach(function_body guestFn_finish_child)fin creation_finish_prefix sn ->state_frame sn=state_frame fin ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\
gas_cell mid parent 16=gas_cell fin parent 16 /\gas_cell mid parent 232=gas_cell fin parent 232 /\gas_cell mid parent 8=gas_cell fin parent 8.
Proof.
intros D start rec Layout Cur LowRec Before U P Hit RunAll Low Ev Fc Fp Gap Placed Room sn mid Lsn Frame Ch Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|
exact(Qz22.declaration_domain guestAst (set_structs ctxt(sourceInitialState input)) s0 D)]).
pose proof(proj1 M)as C.
pose proof(lreach_reached _ _ _ _ Lsn)as Visit.
assert(Lmid:lower<=clock mid)by(pose proof(lreach_tail_clock _ _ _ _ Lsn r z None mid RunAll Run);lia).
assert(Csn:code sn=guest_table)by(change(code(state_frame sn)=guest_table);rewrite Frame;exact(path_code _ _ C _ _ Hit)).
assert(Gsn:globals sn=globals fin)by exact(f_equal(@globals 64 _)Frame).
assert(Msn:memory sn=memory fin)by exact(f_equal(@memory 64 _)Frame).
pose proof Placed as(base & sp & cap & fp & top & C8 & C16 & C232 & Le & Cap & Lb & Fit & Tp & Fpt & Lfp & Ord & Top).
pose proof Fp as(_ & Roof & _);change(w2n parent+280<=2965299200)in Roof.
assert(Fields:parent_fields fin mid parent).
{ intros i I;pose proof(field_small i I)as Small.
destruct(classic(has_word sn(strlit "kind")(n2w 2)))as[Kind|Other].
2:{ rewrite(noncreation_finish_skip sn mid Other Run);unfold gas_cell;rewrite Msn;reflexivity. }
assert(A:w2n(parent+n2w i)%w=w2n parent+i)by exact(Qz1c51.frame_offset parent i Fp Small).
assert(O:scratch_order(w2n(parent+n2w i)%w)(globals sn))by(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]]).
assert(High:w2n heap_limit<=w2n(parent+n2w i)%w)by(change(w2n heap_limit)with scratchStart;lia).
assert(After:w2n child+280<=w2n(parent+n2w i)%w)by lia.
assert(Child:has_word sn(strlit "child")child)by(unfold has_word;rewrite Ch;exact Ev).
destruct(creation_kept_from_heads input ctxt s0 k lower fin sn mid child rec D Layout Hit Ev Cur LowRec Fc
Visit Frame Child Kind Run Lmid)as(_ & Keep & _).
unfold gas_cell;rewrite(Keep (parent+n2w i)%w ltac:(lia) (or_intror After)),Msn;reflexivity. }
destruct(creation_scratch_order sn mid(w2n parent) Csn ltac:(rewrite Gsn;exists fp,top;split;[exact Fpt|split;[exact Tp|lia]]) Run)
as(fp' & sp' & Fp' & Sp' & Ord').
pose proof Fp' as Fm;rewrite(creation_frame_ptr sn mid None Csn Run),Gsn,Fpt in Fp';injection Fp' as <-.
destruct Ord' as(O1 & O2).
split.
{ exists base,sp,cap,fp,sp';rewrite(Fields 8 ltac:(cbn;tauto)),(Fields 16 ltac:(cbn;tauto)),(Fields 232 ltac:(cbn;tauto)).
refine(conj C8(conj C16(conj C232(conj Le(conj Cap(conj Lb(conj Fit(conj Sp'(conj Fm(conj Lfp(conj O1 O2))))))))))). }
split;[exact(room_transfer fin mid parent prev Fields Room)|].
split;[exact(initialized_creation_heap input ctxt s0 k fin sn mid D Hit Lsn Run)|].
split;[exact(Fields 16 ltac:(cbn;tauto))|split;[exact(Fields 232 ltac:(cbn;tauto))|exact(Fields 8 ltac:(cbn;tauto))]].
Qed.
End Qz2ffc.

Module Qz2ffd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.

Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import Qzd8a Qz7e Qz3 Qze5 Qz46 Qz17 Qz100d.
Import Qz1a3 Qz45b Qzdb Qz2ff Qz50 Qz1d Qz2b2.
Import Qz2f0 Qz162 Qz4b Qz843 Qz151 Qz44f Qz2a3.
Import Qz1c5 Qzedb Qz4ac Qz1c6 Qz2c4 Qzf Qz455.
Import Qz25f Qz2c3 Qz34d Qzfc Qz202c Qz1c51 Qz2bc.
Import Qz22 Qz60f Qz5f2 Qzd91 Qz4be Qz44e Qz2cd.
Import Qz1217 Qz113c Qz1ea2 Qz203d Qz1adc Qz1ae6 Qzf43.
Import Qzf47 Qz1c1 Qzf4e Qz13a3 Qz44d Qz250 Qz2c1.
Import Qz2049 Qz13c1 Qz204e Qz863 Qz13ce.
Import Qz13be Qz1b67 Qz1218 Qz1219 Qz18 Qz1f55.
Import Qz2ff7 Qz240e Qz2032 Qz1a81 Qz21ec Qz1a82.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import Qz2ffb Qz2ff8 Qz2ffc Qz204d Qz39b Qz46 Qz2ffa Qz1c6 Qzf Qz5f2 Qz34d Qz1a3 Qz1c51.
Theorem timed_clean_bank_watch input ctxt s0 k lower head(x y:state 64 HostMemory.HostMemory) j:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start lower ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cleanup_step(dec_clock x)y j ->lower<=clock y ->
banked_buffer_head start x ->
(forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) ->
(forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell x rec 8=panSem.Word prev ->w2n(load_table(memory x)rec 48)<=w2n prev) ->
(forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->gas_cell x rec 8=panSem.Word prev ->
(forall mid ep en r z,reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame(dec_clock x) ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->evaluate(Qz455.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
reached Qz1d.entry_call start Qz34d.finish_body en ->state_frame en=state_frame ep ->
evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->
(((forall ds a,lreach(function_body guestFn_finish_child)en finish_dispatch ds ->memory ds=memory en ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart))) /\
(((forall ds v a,lreach(function_body guestFn_finish_child)en finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\
(((forall x args body ls rt,lreach(function_body guestFn_finish_child)en incorporate_success_call x ->
Qz7e.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
owned_merge_log(set_locals ls(dec_clock x))parent(incorp_watch parent prev) /\repayment_union_sites x(incorp_watch parent prev)))))) ->
exists child rec parent prev rest root stack fp,
executing_stack_state x child rec /\nested_frames root stack((child,rec)::(parent,prev)::rest) /\
spill_chain x child rec((child,rec)::(parent,prev)::rest) /\launch_chain start x root rec stack /\parked_banks(memory x)((parent,prev)::rest)=true /\
placed_frame_buffer x child /\FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\parked_buffers(memory x)fp((child,rec)::(parent,prev)::rest)=true /\
(forall a,parent_watch parent prev a ->memory y a=memory(dec_clock x)a) /\empty_word y /\FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory x)rec 56)) /\active_child y parent /\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\bank_excludes_record y parent prev /\placed_stack y parent.
Proof.
intros D start Layout U P H Pre On Run Ony Step Low Bx SO SM CB.
destruct Bx as(child & rec & tail & root & stack & Ex & N & Ch & L & Pk & PB & fp & Fm & Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Loop:reached Qz1d.entry_call start frame_loop x)by exact(reached_trans _ _ _ _ _ _ H(buffer_prefix_reached head x Pre)).
destruct(frame_loop_enter x On)as(w & G & Pos & Cl).
assert(Iter:reached Qz1d.entry_call start frame_iteration(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:driver_active y)by(destruct(frame_loop_enter y Ony)as(w' & G' & Pos' & _);exists w';split;assumption).
destruct(continuing_epilogue_trace_timed(dec_clock x)y j(proj1 Mx)Run Act Step)
as(mid & ep & en & AtMid & Frame & Sel & Epi & Route & Edge & Visit & Before & _).
assert(Ven:reached Qz1d.entry_call start Qz34d.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
destruct(timed_entry_transport input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi & Keys).
pose proof Ex as((Act0 & Cur0 & _ & _) & _ & (ev1 & rec1 & Act1 & Cur1 & Fr1 & Rlo & Rhi1 & SW)).
assert(E1:rec1=rec)by(change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur0;rewrite Cur0 in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
assert(E2:ev1=child)by(unfold active_child in *;rewrite Act0 in Act1;injection Act1 as ->;reflexivity);subst ev1.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur0).
destruct(reached_finish_kind start en rec(proj1 M)Ven CurEn)as(kd & G16 & Nz).
assert(K:gas_cell x rec 16<>Word(n2w 0)).
{ intros Z;apply Nz;destruct Fr1 as(_ & FrH & _).
assert(Bd:w2n rec+16<dimword 64)by(assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia).
assert(Hc:memory en(rec+n2w 16)%w=memory(dec_clock x)(rec+n2w 16)%w)
by(apply Hi;rewrite frame_slot_offset by exact Bd;change(w2n heap_limit)with scratchStart;lia).
unfold gas_cell in G16;rewrite Hc in G16;change(memory x(rec+n2w 16)%w=Word kd)in G16;unfold gas_cell in Z;rewrite Z in G16;injection G16 as <-;reflexivity. }
destruct(bank_start_facts x child rec tail root stack fp Ex N Ch Pk Fm Buf K)
as(parent & prev & rest & base & sp & cap & -> & Ord & Ev & Cr & Mr & R8 & G0 & Fc & Fp & Gap & Gp & Sc & PlP & B & S & C & Rm & Lim & Stop & End & PBp & Fpl & Rlo' & Rhi).
pose proof(SO parent rec Cr Mr)as SOx.
assert(RfMake:forall ep en r z,
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
reached Qz1d.entry_call start Qz34d.finish_body en ->evaluate(Qz34d.finish_body,en)=(r,z) ->lower<=clock z ->rollback_ready en child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(timed_entry_transport input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
pose proof(evaluate_clock _ _ _ _ Run0)as Bound;apply(timed_ready_fin input ctxt s0 k lower en0 child D Layout ltac:(lia) Ven0);[|exact Fc].
unfold active_child;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(RcMake:forall ep en r z,
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
reached Qz1d.entry_call start Qz34d.finish_body en ->
evaluate(Qz34d.finish_body,en)=(r,z) ->lower<=clock z ->
forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
evaluate(creation_finish_prefix,sn)=(None,mid) ->rollback_ready mid child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(timed_entry_transport input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(timed_ready_creation input ctxt s0 k lower en0 z0 r0 child D rec Layout Cur0' Rlo ltac:(lia) U P Ven0 Run0 L0);[|exact Fc].
unfold active_child;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(Ord8:scratch_order(w2n(rec+n2w 8)%w)(globals x)).
{ pose proof Ex as((_ & _ & _ & (b9 & sp9 & c9 & fp9 & top9 & _ & _ & _ & _ & _ & _ & _ & T9 & F9 & _ & Fo9 & _)) & (bb9 & cc9 & top8 & _ & _ & T8 & Le8 & _) & _).
rewrite T9 in T8;injection T8 as <-.
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
exists fp9,top9;split;[exact F9|split;[exact T9|rewrite frame_slot_offset by lia;lia]]. }
assert(R216:gas_cell x parent 216=panSem.Word(n2w 0))by exact(proj1 SOx).
assert(CrMake:forall ep en r z,
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
reached Qz1d.entry_call start Qz34d.finish_body en ->
evaluate(Qz34d.finish_body,en)=(r,z) ->lower<=clock z ->
(forall sn mid,lreach(function_body guestFn_finish_child)en creation_finish_prefix sn ->state_frame sn=state_frame en ->
FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(creation_finish_prefix,sn)=(None,mid) ->
placed_stack mid parent /\return_room mid parent prev /\(exists hp,heap_ptr_at mid hp /\w2n hp<=scratchStart) /\gas_cell mid parent 16=gas_cell en parent 16 /\gas_cell mid parent 232=gas_cell en parent 232 /\gas_cell mid parent 8=gas_cell en parent 8)).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(timed_entry_transport input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0 & Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(timed_creation_callback input ctxt s0 k lower en0 z0 r0 child parent prev D rec Layout Cur0' Rlo ltac:(lia) U P Ven0 Run0 L0).
- unfold active_child;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
- exact Fc.
- exact Fp.
- lia.
- exact(placed_stack_kept(dec_clock x)en0 parent rec Hi0 Keys0 Fp Rlo Rhi PlP).
- left;unfold gas_cell;rewrite(parent_cell_kept(dec_clock x)en0 parent rec Hi0 Fp Rlo Rhi 216 ltac:(lia));exact R216. }
pose proof(load_cell_word x parent 144)as R144.
destruct(timed_clean_arm_watch input ctxt s0 k lower head x y j child rec parent prev D Layout U P H Pre On Run Ony Step Low Fp Gp Sc Rlo Rhi R8 Rhi1 Ord8
(fun mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz=>
match CB child rec parent prev Ev Cr Mr R8 mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz with
conj Mg(conj CMg IC)=>
let RC:=RcMake ep en r z Route Edge Ven FRun Lz in
let Cr8:=CrMake ep en r z Route Edge Ven FRun Lz in
let RF:=RfMake ep en r z Route Edge Ven FRun Lz in
let Cr2:=fun sn mid L Fr Chd Rn=>match Cr8 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D(conj E8 _))))=>conj A(conj B(conj C0(conj D E8)))end in
let Cr0:=fun sn mid L Fr Chd Rn=>match Cr2 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D _)))=>conj A(conj B(conj C0 D))end in
let EF:=timed_finish_entry_from_start input ctxt s0 k lower head x en ep child rec parent prev _ (n2w 0) base sp cap fp D Layout Late H Pre On Iter Route Edge Ven Rlo Rhi
Ord Ev Cr Mr G0 Fc Fp Gap Gp Sc PlP R144 R216(or_introl eq_refl)B S C Rm Lim Stop End SOx PBp Fm Fpl Mg Cr0 CMg RF RC IC in conj EF(conj(room_from_facts en child rec parent prev EF Cr2)Cr8)end))as(W & E & R3 & R5 & R6 & Rsp & (en' & z' & rv' & FRun' & Fz' & EF' & Cr8' & Hi')).
destruct(finish_height en' z' rv' child rec parent prev EF' Cr8' FRun')as(sp0 & cap0 & S0 & C0 & Room0 & Hz).
pose proof EF' as(_ & _ & _ & _ & _ & sp1 & cap1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S1 & C1 & _ & Lim1 & _).
rewrite C0 in C1;injection C1 as <-.
assert(HBy:exists sp',gas_cell y parent 16=panSem.Word sp' /\w2n sp'<=w2n(load_table(memory x)parent 232)).
{ exists(sp0+n2w 1)%w;split.
- unfold gas_cell;change(memory(state_frame y)(parent+n2w 16)%w=panSem.Word(sp0+n2w 1)%w);rewrite Fz';exact Hz.
- assert(H232:w2n heap_limit<=w2n(parent+n2w 232)%w).
{ pose proof Fp as(FpL & FpH & _);assert(E0:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite frame_slot_offset by lia;change(w2n heap_limit)with scratchStart;lia. }
assert(Cx:load_table(memory x)parent 232=cap0).
{ unfold load_table;change(theWord(memory(dec_clock x)(parent+n2w 232)%w)=cap0);rewrite <-(Hi' _ H232);unfold gas_cell in C0;rewrite C0;reflexivity. }
rewrite Cx,frame_slot_offset by(assert(E1:1024<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(R9:bank_excludes_record y parent prev).
{ exists base,cap,(load_table(memory x)rec 48).
split;[unfold gas_cell;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[unfold gas_cell;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[exact Rsp|split;[exact(SM rec prev Cr R8)|exact End]]. }
assert(R8p:placed_stack y parent).
{ destruct HBy as(sp' & S' & Le').
destruct SW as[Z|SWc];[exfalso;exact(K Z)|].
unfold saved_words_check,frame_order_check in SWc;rewrite !Bool.andb_true_iff,!N.leb_le in SWc.
destruct SWc as((_ & _) & ((Lo56 & Le56) & _)).
pose proof PlP as(b1 & s1 & c1 & f1 & t1 & B1 & _ & _ & _ & _ & Lb1 & _).
rewrite B in B1;injection B1 as <-.
assert(Cx:load_table(memory x)parent 232=cap)by(unfold load_table;unfold gas_cell in C;rewrite C;reflexivity).
rewrite Cx in Le'.
pose proof(SM rec prev Cr R8)as Mp.
exists base,sp',cap,(load_table(memory x)rec 56),(load_table(memory x)rec 48).
split;[unfold gas_cell;rewrite(W(parent+n2w 8)%w(or_intror(ex_intro _ 8(conj(or_introl eq_refl)eq_refl))));exact B|].
split;[exact S'|].
split;[unfold gas_cell;rewrite(W(parent+n2w 232)%w(or_intror(ex_intro _ 232(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))eq_refl))));exact C|].
split;[lia|split;[lia|split;[exact Lb1|split;[exact Stop|split;[exact Rsp|split;[exact R3|split;[lia|split;[lia|lia]]]]]]]]. }
exists child,rec,parent,prev,rest,root,stack,fp;repeat(split;[assumption|]);assumption.
Qed.
End Qz2ffd.

Module Qz2ffe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import panSem.
Import lemmas.
Import alignment.
Import alist.

Import extra.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import ffi.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.


Import Qz7e Qz3 Qze5 Qz17 Qz100d Qz1a3 Qz45b.
Import Qzdb Qz50 Qz1d Qz2f0 Qz162 Qz843 Qz151.
Import Qz2a3 Qz1c5 Qz1c6 Qz2c4 Qzf Qz455 Qz25f.
Import Qz2c3 Qz34d Qzfc Qz1c51 Qz2bc Qz22 Qz60f.
Import Qz5f2 Qz437 Qz4be Qz1217 Qz203d Qz1adc Qz1ae6.
Import Qzf43 Qzf47 Qz1c1 Qzf4e Qz250.
Import Qz1218 Qz13d2 Qz18 Qz1f55 Qz206c Qz200d.
Import Qz1a81 Qz21ec Qz1a82.
Open Scope N_scope.
Local Opaque evaluate.
Open Scope N_scope.
Import Qz2ffd Qz204d Qz39b Qz46 Qz2ffa Qz1c6 Qzf Qz5f2 Qz34d Qz1a3 Qz1c51.
Theorem timed_clean_pop input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(lower+1) ->unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
(forall head x y j,reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->cleanup_step(dec_clock x)y j ->lower+1<=clock y ->
banked_buffer_head start x ->
(forall parent rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->holds(suspended_output parent rec)(memory x)) /\
(forall rec prev,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell x rec 8=panSem.Word prev ->w2n(load_table(memory x)rec 48)<=w2n prev) /\
(forall child rec parent prev,FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=Word parent ->gas_cell x rec 8=panSem.Word prev ->
(forall mid ep en r z,reached frame_iteration(dec_clock x)frame_finish_select mid ->state_frame mid=state_frame(dec_clock x) ->
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid) ->evaluate(Qz455.epilogue_call,mid)=(None,ep) ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep) ->
child_run finish_invocation(set_var(strlit "err2")(ValWord(n2w 0))ep)Qz34d.finish_body en ->
reached Qz1d.entry_call start Qz34d.finish_body en ->state_frame en=state_frame ep ->
evaluate(Qz34d.finish_body,en)=(r,z) ->finish_or_error r ->lower+1<=clock z ->
(((forall ds a,lreach(function_body guestFn_finish_child)en finish_dispatch ds ->memory ds=memory en ->
evaluate(incorporate_success_call,ds)=(None,a) ->parent_fields ds a parent /\exists hp',heap_ptr_at a hp' /\w2n hp'<=scratchStart))) /\
(((forall ds v a,lreach(function_body guestFn_finish_child)en finish_dispatch ds ->
evaluate(incorporate_success_call,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent))) /\
(((forall x args body ls rt,lreach(function_body guestFn_finish_child)en incorporate_success_call x ->
Qz7e.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->
owned_merge_log(set_locals ls(dec_clock x))parent(incorp_watch parent prev) /\repayment_union_sites x(incorp_watch parent prev))))))) ->
bb_clean_res start(lower+1).
Proof.
intros D start Layout U P Res head x y j H Pre On Run Ony Low Bx _ Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(timed_clean_bank_watch input ctxt s0 k(lower+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(B:base_addr start=n2w sourceBase)by exact(declaration_base _ _ _ D).
pose proof(evaluate_clock _ _ _ _ Run)as Ck.
assert(Cy:clock y<=clock x)by(change(clock y<=clock(dec_clock x))in Ck;unfold dec_clock in Ck;cbn in Ck;lia).
assert(Lx:lower<=clock x)by lia.
assert(Obs:observed_equal x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(R4:forall i,i=24 \/i=32 \/i=40 ->memory y(parent+n2w i)%w=memory x(parent+n2w i)%w).
{ intros i I;apply(W(parent+n2w i)%w);right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity]. }
exact(pop_reassembly start x y lower child rec parent prev rest root stack fp M B U P Lx N Ch L Pk Fm Buf Cy Obs R3 R4 R5 R6 E R8 R9).
Qed.
End Qz2ffe.

Module Qz2fff.
Import Qz1a81 Qz2ffd Qz2ffe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz206f Qz1c53 Qz21c2 Qz20c9 Qz2094 Qz1f55 Qzdb Qz13d2 Qz13cd Qz1bf Qz250 Qz1c5 Qz1c6 Qz1c2 Qz7f Qz2e3 Qzf43 Qzf Qz2a3 Qz457 Qz60f Qz10 Qz1911 Qz7e Qz2e8d Qz2e90 Qz2e97 Qz5 Qz1d Qzc Qz2db.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters SourceSemantics.

(* Only saved creations below the frame being popped can need a key
   reservation after a cleanup. The parent watch keeps their link cells. *)
Definition suspended_creation {F}(x:state 64 F):=
exists child top tail p r,current_chain x child top tail /\List.In(p,r)tail /\gas_cell x r 16=panSem.Word(n2w 2).

Lemma payment_cleanup_keys input ctxt s0 k cut head x y j bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start(cut+1) ->unpaired_releases_from Qz1d.entry_call start(cut+1) ->
saved_pair_words Qz1d.entry_call start(cut+1) ->clean_residuals start cut ->
reached Qz1d.entry_call start driver head ->Qzf43.driver_prefix head x ->
enters_loop frame_guard x=true ->evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut+1<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->cleanup_step(dec_clock x)y j ->
(suspended_creation x ->preserves_regions x y bs tx msg fence first) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Cost Bx Keys Step Pass.
split;[exact(timed_clean_pop input ctxt s0 k cut D Layout U P Res head x y j H Pre On Run Ony Low Bx Cost Step)|].
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO & SM & CB).
destruct(timed_clean_bank_watch input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)
as(child & rec & parent & prev & rest & root & stack & fp & Ex & N & Ch & L & Pk & PB & Fm & Buf & W & E & R3 & R5 & R6 & R9 & R8).
assert(Obs:observed_equal x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:current_chain x child rec ((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
destruct(classic(suspended_creation x))as[Yes|No].
- exact(payment_key_return bs tx msg fence first start x y child rec parent prev rest Bx C R5 R6 Obs (Pass Yes) Keys).
- inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above Gap];subst.
assert(Ct:current_chain y parent prev rest).
{ split;[exact R5|split;[exact R6|]].
inversion Ch as[|? ? a b k0 m fs0 Kind Link More];subst.
destruct(spill_head _ _ _ _ More)as(tl & T);injection T as <- <- <-.
exact(transport_spill_links x y parent prev _ _ More (proj1(nested_link_cells _ _ _ _ _ Sub)) Obs). }
apply(payment_key_chain bs tx msg fence first y parent prev rest Ct).
intros p r I Tag;exfalso;apply No.
exists child,rec,((parent,prev)::rest),p,r;split;[exact C|split;[exact I|]].
rewrite <-Tag; symmetry;apply Obs;exact(proj1(nested_link_cells _ _ _ _ _ Sub) (p,r) I 16 ltac:(cbn;tauto)).
Qed.

Definition payment_cleanup_rule {F}(start head:state 64 F) cut bs tx msg fence first :=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->cleanup_step(dec_clock x)y j ->
(suspended_creation x ->preserves_regions x y bs tx msg fence first) ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y.

Definition payment_writer_effects {F}(start head:state 64 F) cut bs tx msg fence first (Live:state 64 F->Prop) :=
forall x y j,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->
evaluate(frame_iteration,dec_clock x)=(None,y) ->enters_loop frame_guard y=true ->
Live x ->Live y ->cut<=clock y ->source_work statement_steps frame_iteration(dec_clock x)=Some j ->
banked_buffer_head start x ->payment_key_stack bs tx msg fence first x ->
(cleanup_step(dec_clock x)y j ->suspended_creation x ->preserves_regions x y bs tx msg fence first) /\
(~cleanup_step(dec_clock x)y j ->forall pc (b:word 8),
eval(dec_clock x)(gas_load(strlit "ev")0)=Some pc ->
eval(frame_call_state(before_selection(dec_clock x))pc)frame_opcode_fetch=Some(ValWord(w2w b)) ->
let a:=frame_call_state(before_selection(dec_clock x))pc in
~priced_stack_at a b ->List.In(w2n b)packet_writers ->~read_memory_code a(w2n b) ->
reached driver head frame_dispatch_call a ->
forall u,evaluate(frame_dispatch_call,a)=(None,u) ->y=leave_dispatch(dec_clock x)u pc ->
banked_buffer_head start y /\payment_key_stack bs tx msg fence first y).

Lemma payment_writer_reduce {F}(start head:state 64 F) cut bs tx msg fence first Live:
payment_cleanup_rule start head cut bs tx msg fence first ->
payment_writer_effects start head cut bs tx msg fence first Live ->
payment_writer_keys start head cut bs tx msg fence first Live.
Proof.
intros Cleanup Effects x y j Pre On Run Next Lx Ly Time W Bank Keys Cases.
destruct(Effects x y j Pre On Run Next Lx Ly Time W Bank Keys)as(Pop & Dispatch).
destruct(classic(cleanup_step(dec_clock x)y j))as[C|NC].
- exact(Cleanup x y j Pre On Run Next Time W Bank Keys C(Pop C)).
- destruct Cases as[C|(pc & b & Pc & Fetch & No & Writer & Bad & Site & u & Call & End)];[contradiction|].
exact(Dispatch NC pc b Pc Fetch No Writer Bad Site u Call End).
Qed.
End Qz2fff.
